#!/usr/bin/env bash
# Rebuild the certificate and its Section 2–3 dependencies against cached Mathlib.
set -euo pipefail

if (( $# > 1 )); then
  echo "usage: $0 [prepared-lake-environment]" >&2
  exit 2
fi
here=$(cd "$(dirname "$0")" && pwd)
project=$(cd "$here/../../section-2-3-lean" && pwd)
lake_env=$(cd "${1:-$project}" && pwd)
toolchain=$(cat "$project/lean-toolchain")
expected_version=${toolchain##*:v}

cd "$lake_env"
unset LEAN_PATH
lean_prefix=$(lake env lean --print-prefix)
compiler="$lean_prefix/bin/lean"
version=$("$compiler" --version)
case "$version" in
  "Lean (version $expected_version,"*) ;;
  *) echo "Expected $toolchain, found $version" >&2; exit 1 ;;
esac
mathlib="$lake_env/.lake/packages/mathlib"
if [[ -f "$lake_env/Mathlib.lean" ]]; then
  mathlib="$lake_env"
fi
expected_rev=$(python3 - "$project/lake-manifest.json" <<'PY'
import json
import sys
from pathlib import Path

packages = json.loads(Path(sys.argv[1]).read_text())["packages"]
print(next(package["rev"] for package in packages if package["name"] == "mathlib"))
PY
)
actual_rev=$(git -C "$mathlib" rev-parse HEAD)
if [[ "$actual_rev" != "$expected_rev" ]]; then
  echo "Expected Mathlib $expected_rev, found $actual_rev" >&2
  exit 1
fi
echo "$version"
echo "Mathlib $actual_rev"
python3 -B "$here/export_rows.py" --check

out=$(mktemp -d "${TMPDIR:-/tmp}/section-four-check.XXXXXX")
trap 'rm -rf -- "$out"' EXIT
mkdir -p "$out/ChenSections"
lake_path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$lake_path"
compile() {
  local root=$1 module=$2
  echo "Checking $module"
  "$compiler" -R "$root" -o "$out/$module.olean" "$root/$module.lean"
}
for module in Manuscript LowerCounting RangeAssembly MiddleSwitch MiddleOrdinary; do
  compile "$project" "ChenSections/$module"
done
for module in CellCertificate SectionFourRows CellNormalization CellTransfer BetaZero \
    CellSieveAssembly CellOrdinaryDeletion OrdinaryProgression WeakestCellVolume; do
  compile "$here" "$module"
done

cat > "$out/Audit.lean" <<'LEAN'
import CellOrdinaryDeletion
import WeakestCellVolume
import Lean.Util.CollectAxioms

open Lean Elab Command

#check SectionFour.volumeLower_of_minimum_margin
#check SectionFour.records_checked
#check SectionFour.sectionFourCoverage_real
#check SectionFour.Cell.quadratic_progression_error_of_modulus
#check SectionFour.Cell.triangular_progression_error
#check SectionFour.Cell.rawScore_le_ordinaryTotal
#check SectionFour.all_even_of_cell_estimates
#check SectionFour.all_even_of_raw_cell_estimates

run_cmd do
  let env ← getEnv
  let names := env.constants.fold (init := #[]) fun names n info =>
    if info.isTheorem && !n.isInternal &&
        ([`SectionFour, `ChenSections].any (·.isPrefixOf n)) then names.push n else names
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for n in names.qsort Name.lt do
    let dependencies ← collectAxioms n
    unless dependencies.all (allowed.contains ·) do
      throwError "{n} uses unapproved axioms {dependencies}"
  logInfo m!"Audited {names.size} project theorems"
LEAN
"$compiler" -R "$out" "$out/Audit.lean"
