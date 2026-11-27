"""Prepare the pinned classical linear-sieve modules for the Lake build.

Run with Python 3 from any directory. With --source PATH, PATH is a checkout
of lixiang90/chen_theorem containing formal/ChenTheorem/. Otherwise the
individual files are fetched from the immutable GitHub revision below.
"""
import argparse
import hashlib
from pathlib import Path
from urllib.request import urlopen

REVISION = "11dcca8fc3ab340358503278c46d72aef072a6e7"
DIRECTORY = "ChenTheorem/Lemma9/LinearSieve"
BASE_URL = f"https://raw.githubusercontent.com/lixiang90/chen_theorem/{REVISION}/formal/{DIRECTORY}"
ORIGINAL_SHA256 = {
    "BuchstabAbelian.lean": "930e770b68812bc33bd3ae405e8b38e05c70086f8c7aeee160c4b9bd4cfab3ee",
    "BuchstabFunction.lean": "630c304497273d47efe42ef3d739b99e57f0bfc32527abffbd285334235142af",
    "BuchstabLaplace.lean": "8d73a671df4accf215702cb5b88ede85976e370139f7141a7aea52f040727e77",
    "BuchstabLaplaceEquation.lean": "fb7d0a2e5556c37499b2f2761de1af987c3efca61ec845fba4c9490d2565138d",
    "BuchstabLaplaceEvaluation.lean": "29ae3ff49f0ac84769327503ced057ed1bfa9d1ff00843162e923e24df686d2c",
    "ContinuousConvergence.lean": "8d8e3963a13b42b71ad4b0697bdac1eece17bc707d0141d1769d810aa9d2df20",
    "ContinuousEndpoint.lean": "568feacfbedf6db20005d5aa3deba308b4ad21b388ea0b753d4cad19aaf85dae",
    "ContinuousErrorDecay.lean": "720e15309d5ee00118932c2ed9cf9cc3be53e0db72215a5a043fc0e6c1371f7a",
    "ContinuousErrorDerivative.lean": "b4d6ad4ba3c05159971c2046a9173a149f18646e876adf3ebe5761cf872db6dc",
    "ContinuousErrorRegularity.lean": "08189036cb868e68e55dc4fb2d36a77f15edc43c11f91f694c9aa1a6ebb0c54f",
    "ContinuousErrors.lean": "e5c69b7703b29adfc3d4542f854295e341437c06e5bc64df7e2ceb5821cf51b6",
    "ContinuousFunctions.lean": "b2d93c3215ec8ea68b113749c13abe52f9d2480fbd9262a56d45431f2e55a2b2",
    "ContinuousInitial.lean": "a4f0da613acb437c860c29e57a6f1d0ad8be02a9aa6e975c77327ae1a252fcdd",
    "ContinuousMass.lean": "36d68febe88af7e86042ddd612592642505c2ddbfc7760ffb4a768baecfdf0a5",
    "ContinuousPairing.lean": "d783e6b91f96b71f812b1038db9f28c051fd6d9ac0c516783667ad7058e51bfa",
    "ContinuousPartials.lean": "1d4646f5f3989efea22de0bd29823b5a20f3ddff297c73e93154ea8bad2710bc",
    "ContinuousTail.lean": "6c850a4163dd2b75002fbed9f290ecbd0626a6af8c22d797f2b054943ca440e7",
    "ContinuousTailDerivative.lean": "4e70065c9dd9cd026a8727e75dd01fdc4805e58a39c4ed7c66f8ef43dda2ee08",
    "ContinuousTailMass.lean": "867d16de6cbe37bc619832f57023432d24c0ec4cf7eb5df1ce3842fecc540fd4",
    "ContinuousTermDerivative.lean": "d058af5fe7aa263a803857f5bf1af5530a6e485d3652af151cf8a4a7475f3197",
    "ContinuousTerms.lean": "dbf9c9162d271172907e112469f51522ab1a8162e61bed5d7d6bb44c391b79b9",
    "ContinuousUpperSmooth.lean": "a62fa39e4d8577ef9b7487f217d129bb86bd8ac84410e9e9792e1a6328e9080e",
    "EulerGammaIntegral.lean": "a84e0ee8f9ce5678474a8d2ae5874b3997bdb9ee52a58cbdc1deb81f3164ac19",
    "ExponentialIntegral.lean": "fc69289fb84afb384956e62f3f93ad04fc7fc805aa8a128ab4eb9337c9524a0e",
    "InitialConstantCalibration.lean": "55fa3d0c3d0de0b66b87fbcc12c81ffda52a720a07bfcd7420c02f7084cf902a",
    "NOTICE": "5b2fce5ca63f8481cf7343ab670400f946d1eb4599016656b848cca5e288927c",
    "LICENSE": "b40930bbcf80744c86c46a12bc9da056641d722716c378f5659b9e555ef833e1",
}
ADAPTATIONS = {
    "ContinuousTail.lean": (
        b"import ChenTheorem.Lemma9.LinearSieve.RosserExactLevel",
        b"import Mathlib",
    ),
    "BuchstabLaplace.lean": (
        b"(p := 1) (by norm_num) le_rfl ht",
        b"(p := 1) (by norm_num) (by norm_num) ht",
    ),
}


def prepare(source, destination):
    target = destination / DIRECTORY
    target.mkdir(parents=True, exist_ok=True)
    for name, digest in ORIGINAL_SHA256.items():
        if source:
            data = (source / "formal" / DIRECTORY / name).read_bytes()
        else:
            with urlopen(f"{BASE_URL}/{name}", timeout=45) as response:
                data = response.read()
        data = data.replace(b"\r\n", b"\n")
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError(f"Pinned source hash mismatch for {name}")
        if name in ADAPTATIONS:
            original, replacement = ADAPTATIONS[name]
            if data.count(original) != 1:
                raise ValueError(f"Adaptation target mismatch for {name}")
            data = data.replace(original, replacement, 1)
        path = target / name
        if not path.exists() or path.read_bytes() != data:
            pending = path.with_suffix(path.suffix + ".tmp")
            pending.write_bytes(data)
            pending.replace(path)
    print(f"Prepared {len(ORIGINAL_SHA256) - 2} Lean modules at {target}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path)
    parser.add_argument("--destination", type=Path,
                        default=Path(__file__).resolve().parent / ".lake" / "chen-sieve-calibration")
    args = parser.parse_args()
    prepare(args.source, args.destination)
