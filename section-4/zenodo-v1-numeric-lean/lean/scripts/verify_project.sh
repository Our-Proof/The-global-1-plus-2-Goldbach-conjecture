#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
LEAN_THREADS=${LEAN_THREADS:-2}
LEAN_MEMORY_MB=${LEAN_MEMORY_MB:-8192}
# Bind the whole process tree to four allowed CPUs by default on Linux.
if [[ $(uname -s) == Linux && ${SECTION4_PINNED:-0} != 1 ]]; then
  if ! command -v taskset >/dev/null; then
    echo 'ERROR: Linux taskset is required for the resource guard.' >&2; exit 1
  fi
  CPU_SET=${CPU_SET:-$(python3 -c 'import os; print(",".join(map(str,sorted(os.sched_getaffinity(0))[:4])))')}
  export SECTION4_PINNED=1
  exec taskset -c "$CPU_SET" nice -n 10 bash "$0" "$@"
fi
if [[ $(uname -s) == Linux ]]; then
  # Per-process address-space limit; Lean's own heap limit is separately lower.
  ulimit -v "${ADDRESS_SPACE_KIB:-12582912}"
fi
mkdir -p verification .lake/build/lib/lean/Section4
{
  date -Is
  hostname
  lean --version
  lake --version
  printf 'Lean threads: %s\nLean memory limit MB: %s\n' "$LEAN_THREADS" "$LEAN_MEMORY_MB"
  if [[ $(uname -s) == Linux ]]; then taskset -pc $$; fi
  printf 'mathlib revision: '
  git -C .lake/packages/mathlib rev-parse HEAD
  printf 'Manifest root: '
  python3 -c 'import json; print(json.load(open("lake-manifest.json"))["name"])'
} > verification/environment.log
python3 scripts/build_inputs.py | tee verification/build-inputs.log
python3 scripts/check_sources.py | tee verification/source-check.log
modules=(Certificate Representation Bounds Weights WeightedComparison Interval CertificateData CertificateResults Final ArithmeticSieve Normalization Concrete ParityBridge WeightIntegrals)
: > verification/build.log
for module in "${modules[@]}"; do
  printf '\n=== Section4.%s ===\n' "$module" | tee -a verification/build.log
  lake env lean -j"$LEAN_THREADS" -M"$LEAN_MEMORY_MB" "Section4/$module.lean" \
    -o ".lake/build/lib/lean/Section4/$module.olean" 2>&1 | tee -a verification/build.log
done
lake env lean -j"$LEAN_THREADS" -M"$LEAN_MEMORY_MB" Section4.lean \
  -o .lake/build/lib/lean/Section4.olean 2>&1 | tee -a verification/build.log
lake env lean -j"$LEAN_THREADS" -M"$LEAN_MEMORY_MB" Audit.lean \
  2>&1 | tee verification/axioms.log
python3 scripts/audit_axioms.py verification/axioms.log
: > verification/kernel.log
# Sequential module replay: no implicit all-library/full-server parallel build.
for module in "${modules[@]}"; do
  printf '\n=== REPLAY Section4.%s ===\n' "$module" | tee -a verification/kernel.log
  lake env leanchecker --verbose "Section4.$module" 2>&1 | tee -a verification/kernel.log
done
python3 scripts/build_inputs.py --verify | tee -a verification/build-inputs.log
# The umbrella has no new declarations; the individual modules above are replayed.
printf '\nALL MODULES COMPILED, EXPORTED THEOREMS AUDITED, PROJECT MODULES REPLAYED.\nANALYTIC BRIDGE STILL REQUIRED.\n' \
  | tee -a verification/build.log verification/kernel.log
