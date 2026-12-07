#!/usr/bin/env python3
"""Extract exact, source-pinned certificates from Section 4 printed records.

All certificate arithmetic is stdlib fractions.Fraction or integer arithmetic.
The verifier is deliberately not imported. Printed interval labels are checked
but NEVER interpreted as the exact endpoints. This checks recorded numbers;
it does not prove the analytic estimates that produced those numbers.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
from pathlib import Path
import re
import shlex
import sys
from fractions import Fraction
from typing import Any

PINNED_COMMIT = "d5de7d8279fa276736c7413eae9557bd59670378"
EXPECTED_RUNS = 104
EXPECTED_CELLS = 2019
EXPECTED_OPTIONS = 10675
EXPECTED_ENDPOINT_SCALE = 256
BUDGET_SCALE = 10**9
START = Fraction(43)
END = Fraction(4600)

# SHA256 of EVERY file in the pinned section-4 directory. At extraction setup,
# each file's Git blob SHA1 was also checked against the recorded commit tree.
PINNED_SHA256 = {
    "README.md": "777b6271750937bd975b2371b8487b1eca0d000bb753e4f01b3ca49f012b648b",
    "analytic-bounds.pdf": "e97104740052c8fbb1dd9133a6c61bac9d8b5ec18262c36b69687035caa58100",
    "analytic-bounds.tex": "b2e4c2371318787e90c2e1b487bba303c0052259c1d8e7b2e42d702a55428ad4",
    "commands.txt": "5c9a0aad2c6466c602cc1ac8b701b687db42e6deb2a35469601261a66cfcd0ab",
    "runs/001.log": "2559b88f8c137d53beb4bef4478c1cef5d37e7dd4752b33b4f01d0d3050b2fac",
    "runs/002.log": "1f06c4b55feb2e84262b1f22f1ae5d3be661a766894b2920bf52573a24d7ad45",
    "runs/003.log": "51bb73efc4c07e4686630d04eac25f9d21d3855a67778d722e4f7dead578256d",
    "runs/004.log": "b1ff4115e934aad678c6372a3513f8330726d82b603ea8adb7f03fd28572bbd5",
    "runs/005.log": "8f01b9f00eb511d1e9fd8ee85cb807b2f225ba2b94740f584449aade8af310da",
    "runs/006.log": "3a37e57895baf7f908b748dca0366a0c2ab298e425f8a08505594444f86c9942",
    "runs/007.log": "bcb46441d050f1659f0084b0f0bd78634a55a53260c0415fcc064b919fec1686",
    "runs/008.log": "bf8e36542787cefcf7b75afa6b373454c8688bb01898741109efeb159f239f1a",
    "runs/009.log": "9e85d150156bbf1b6568bab89c0f82cf87d7154ea7d1c1dbe647b3ca9d0c2a44",
    "runs/010.log": "6e44a6338d218fc531089bade643bb909424575432ebda12398483dc36b7a738",
    "runs/011.log": "81418418b1030cc91cdb44c9493bfe3551fdb32cf6f45d17fe9d61fd6dbb9cfc",
    "runs/012.log": "9588f37da9eb2f5cfd630aea52021030cdc189b6a5ee1f20d18d968008ad6bec",
    "runs/013.log": "004819ff12ce7354d4e6ae7caf5cdec6af091ec1509b86bcfb1a60ef613eca35",
    "runs/014.log": "040cdab899c95d82f82d664264bc77b42de2ac4752aa71216cb25bc9d52f99ab",
    "runs/015.log": "5b8f7de054847a25d2ee6be7fe2353cdef6121d06d084a7c62b28af0c28483d1",
    "runs/016.log": "008baa0bc481c145c0754a230a6b36e69b9e1102613c6fe64aa653b9826f2b0b",
    "runs/017.log": "6abcf4e277ab3f26def451f5697cf71685708fca54f138d193c2022eec42fa56",
    "runs/018.log": "2dd763111bb46d9560520b193a3026467b702d9e59b08d97c1903f1a1f69c515",
    "runs/019.log": "0733bf2604b30408c5e3bc249d0d43164779a9763c0dab1269eadbb8f1200f18",
    "runs/020.log": "fb6295706e14464fc8b662cbf88a48503afee23a2a8b5267d142a6a466f2acc3",
    "runs/021.log": "f68be2432ab6d7af5b61462bb75927de9652ebc2a8c3d7a98eaa0f2c56427394",
    "runs/022.log": "f05e632271f587c891e2105e12d763d4013eaa45ca10496e9f0c72149839a159",
    "runs/023.log": "d091a8694e429d61a2a5f39e65b225bff7624c1ae73d40690608af1c18191c87",
    "runs/024.log": "c1149ab1ea5a776268b14ffea65501ba80a96ce858064887fe5b835fccfc4519",
    "runs/025.log": "b978e6788bf4154d5606acbff6cbf6c25a8ec4bdc920d7245d87f70530113df2",
    "runs/026.log": "c1c67cb4c86ab1bd2e7078de4bd2fd2b10fb797c4158bfb177379d923a3354f3",
    "runs/027.log": "48846e8023b36a1e3a53fae1b291da7bdc250e5042028e1f2107f8f66050ea11",
    "runs/028.log": "8d6fe4448ef66578232ed5b92bb66e3a756bbd0c2182c23e80ba37152c5ee25c",
    "runs/029.log": "13aa800b34fca1c81609a0134693c2ff03e8caa95c9e9da1c01a55aa58e17c9b",
    "runs/030.log": "e2a6da46c72b723ad1db450d7107401194d6db63cbeeb6089adad9db8f846df6",
    "runs/031.log": "7ee974339495d9c1542d4797edbf467e92164572561a9d90871eae92df1aac89",
    "runs/032.log": "49bdfe3c6ea0ba62e2da862704944d8f3bd7427abf16e7628594a8cceadc899e",
    "runs/033.log": "2d2cb044a5653d0f52ea4d5c1187cf118cbb92535dd8b4511fd76c5f6d8972b7",
    "runs/034.log": "6e6432432d6728d77a78a1261495565b68783a4eafb7bbf3426c4afdf54ecd46",
    "runs/035.log": "034a125d32161192fa5c4ef63929257cbbffc670d1675e22c15a2d0187056ab1",
    "runs/036.log": "18baf42f6fffe4eb97a6c990dd6194c54ab68cfbe43cf60fb8a5b5bdc4811b16",
    "runs/037.log": "354ca9950b116c58b8eced466397f0dcb1a37fe433c1c2fe46e6d0efd65688b0",
    "runs/038.log": "24453137a048a62265fd2e7fb06ff62c824225c56776fdf32ae05352afd0aa45",
    "runs/039.log": "c2030903d219ca73bdce7f0c4346f9b394f2be88ee4ebf5a27d149aecd2a81a2",
    "runs/040.log": "43f9c42685cfc076e93aa407b7812179494100942947bfd587f502d737710128",
    "runs/041.log": "f3510fea215f62e45d7d1604c12fd69b2d2892549e92ade80a9d85ba5c815217",
    "runs/042.log": "6464e8e5a2e763085d7fbb048c8633f623309486c12a6ea0be0f45a8406a675d",
    "runs/043.log": "b64abf052527de6033bc25ae22dfceb3807901cd351b6086c0b51189e05a3dfa",
    "runs/044.log": "51deb23ffb9fd4f8a7394eb80e0d8d145484cd2ece4b164e7c2b79ba365f70ac",
    "runs/045.log": "2381086360f8debcc2915a201f6de88d7bc9f6f96b16ba0feb04836d87b0bfee",
    "runs/046.log": "b2c860787a42114c5150a886fa9966add341a6ac85669f92e1d0e48e10456366",
    "runs/047.log": "75c2469f23d148445955238deb6ce3c83fe27cd6f6450254b7d9be6c8aa96d86",
    "runs/048.log": "bde1057b509311a25fae16eeb3a91d801f166e8a3ff3389fe3aefa9ae790967f",
    "runs/049.log": "0dbea62c037299d4fe9a952d09f58eab91057d2503d0f114adacef0e5a82e71d",
    "runs/050.log": "3560df479b79e31bb9017a74d3b4949e44ab5e0b2ed69fe55bdf0f172d2e752c",
    "runs/051.log": "126f2b9665840c8b1e32900e3f2000c583798f267f3d2f7606ccc91fa123f6e9",
    "runs/052.log": "24ba06e9f371270a947578adbcdd4b54276effabbe46959c1d9cd180f27686c4",
    "runs/053.log": "4eac2ffafd45d27ce269bae950cfc30e406713136b93437c58d97c822aa7f5bf",
    "runs/054.log": "ff96c3c301f48d65c6e97412e616d3ddadc191263b956d5aa0eaef07e651c4fe",
    "runs/055.log": "cdddacb445f58ea29ca866284eeb37a0cae526d28e30a22992093988d835ea5a",
    "runs/056.log": "f88d522c8ff68778708dc01f19728b1044ff84c9c7e2170e240bff342cf79afb",
    "runs/057.log": "3fa053a585fc0c5a2b173c6117cd1f6fb09bcbe5426b05db0a8d1f830c5a848a",
    "runs/058.log": "d9f302b4cebef615f96bb1ea6c85b0f5755483355ed5ee88dced9e26997ec4ca",
    "runs/059.log": "671df43813bd78b4078e84468e1628c29a5bd73217d4b5c1fdb6da847c6e0885",
    "runs/060.log": "c5e83d0a215d19c0ff0f6c4cb571f4482d4ba44aa8860e4e7300eaa1b19d81fb",
    "runs/061.log": "fdf926519e13a992e2d25226d84d98c22d5e102e061c1f31a2772bec464b3c85",
    "runs/062.log": "88223ae54e774f2430c5490930879ff6413de2621082dfd7bac8689db58b1fd6",
    "runs/063.log": "3550d8e512ba9280415c0e2d4256a98ee96d90fd76d72c4622ae6b21e8a66272",
    "runs/064.log": "8cdc619b0310e2a75de2370188af73833041f3d2552ca8654b322046e922eb29",
    "runs/065.log": "5a6bdd9973e6e4f718458f2b773e54afa9406113be3b7031ef942ebd8153cba3",
    "runs/066.log": "2ea9f5c5b2bae697ff7c23d05ec4234374fd04777f41ad5252d4d31253a9e3a5",
    "runs/067.log": "6f399b87451f4bc8f5024ae78bc4e079be16995132f9a36e7a819d96e32e7090",
    "runs/068.log": "fc75328e70e491b8c702128b9611d92c2cda7a59fe3f54c4c24255659d0732ba",
    "runs/069.log": "d71c0d06f4855991b1144bc37e197795f79ce36a65a629b64e0408469f76d56d",
    "runs/070.log": "fae281402fe6c14c809ac5abb3b5d62654ca34be2d94eb5b652d8a6112256df4",
    "runs/071.log": "eadc538acfc33cdcce2a64be00f4832f92dae5f8fa037322c216dbc2e49a137a",
    "runs/072.log": "54e1697515abba09887dda439025daab4bc735828f8c528e4b2191c3b2e8187d",
    "runs/073.log": "f637d321c45ea8e20573f3d82d0367520d794eae52f8510c2a732dbae7421569",
    "runs/074.log": "77ef0a7602accfc1917cfba975d13c0f96007f679ac0cdec38d25b8ed656d6f9",
    "runs/075.log": "e1fd6f9667977c92096707fcc08a3745d2e6c004589798dfa5429fe055884758",
    "runs/076.log": "1be8e77b855e972f01a905f44b70801c48731e20babee40f7f5d56aeecaf4378",
    "runs/077.log": "33339fcbe7750ff61c2f0acb5728e510e5f0d7b4915f6e73ffc589b51e467382",
    "runs/078.log": "d5515f2c6859fa9fc3a5f389e880b842dd181ef3ba9d6b33daf83e448df39e2b",
    "runs/079.log": "d177f7ccab3dbd37208a6a81c76ac6ccd724928e6e84e4a356440548b50b9c3c",
    "runs/080.log": "5a159a22d7c303ed61cef9d7d1c845a479dad811d3fda720a120a92970b3b3f3",
    "runs/081.log": "f50513fed3a35cee129d2b0cfa9342ede1b240530b194e635bd3492f7f676a36",
    "runs/082.log": "a72fb632fc4718314d6c36437708a357e3fff6c57c06b6f7c3d16eeb83d6fe6c",
    "runs/083.log": "5556e3b7c5fdf0452c025687f4118cb7e730c14cdbe00b2ca833051cd6279046",
    "runs/084.log": "cbfce9bea57d9ef78244696a304a8b3ced5b84ac967ef499fd8d2f750709a4ee",
    "runs/085.log": "ec463f010b5711fa1641408bfbe13adee539b7f06c0a212680aa58cda855ff87",
    "runs/086.log": "955362c96a4dd58606dfb824fc4f441372f6c522ce4dc4779609bf9f7d32647d",
    "runs/087.log": "23fceaea95a8381b3c80cdc03908ae14bca18e6b787a0931a3104e193ed24605",
    "runs/088.log": "9f9a645680ffb288de8cf99e4cba74742dd3cdedd68ef65f95c71038d03fa6f8",
    "runs/089.log": "87491d35aebf823670c489fe52b649fe77f7c35ac3cc0645dc21cbc66e47c84a",
    "runs/090.log": "8a9d6178ddbc3818d5c59d08488a62bc08e22a6c893e8f56dbd8cdfc6e3f489e",
    "runs/091.log": "e4509cc795fec2f8720114ca49e713d34b1878892fda4ff5de37cab98fddd4d0",
    "runs/092.log": "99bbcd4bbba2a410c69772dd35d6bcbcec29b28b0369b1a621bb2967dc27b178",
    "runs/093.log": "14d16b5da252da1d022de8fc501397adde2adfd9cba43c8a971eef6b598c9da6",
    "runs/094.log": "02bca27a2780d045944191cad58498cb7f21ad090c158e5a838e9a1a983b9efd",
    "runs/095.log": "9a5317b63e55b2250b744fc5f62a523d306cb69600a971635144219d713e84ef",
    "runs/096.log": "b649dee175a2e76144e7d26b815437dec38c1a4ab5c770739fdb354a83dbe864",
    "runs/097.log": "c7649d0a61fdde14d34f1f86cf71d366ae8c4e38e8a79c8e94e0c9ba724c6d09",
    "runs/098.log": "481b741161643defd0970d05b13b332927dc9939d2afb70b55d2ddb891e23869",
    "runs/099.log": "892d7d59f8e4bff775585693dccf07875947f46ded9a7cc2b162cfbedee03190",
    "runs/100.log": "4794742ec07dac4635a2f152981b1a2489ad6670d18dbe16c1107f1e65f66609",
    "runs/101.log": "c18c5a3c9e8bc801e06faa59f2e467bb75f1a6ceb70c1f81835cf0f68f2cf125",
    "runs/102.log": "6f6a6200fd78e56e5ab2b11ca03e8ebd6f23163235522701d8a77b32fd8be1f9",
    "runs/103.log": "de33eefcc2530300e406fef418d25682a798f9043fc2ad4c0c5c55325492060a",
    "runs/104.log": "ffa1bec481f1166574219d694f69f3c98ccd4368d1f116bb661cea7a1d3c9b52",
    "verifier/bounds.py": "bfb8a1ec2ce5a7ed58cc984f7539c4b86e63e4a8958e25a2217072c361f9f1a2",
    "verifier/check_primitive.py": "e692b2a92155acc1fa1e4691eff61ad93016eee817e46146f25e150de5f11e41",
    "verifier/conductor.py": "860095cadf08f77060ae3ebcbceea223edf17c5c40fca0282075724d1f0da106",
    "verifier/conversion.py": "15f93908b09ba41c1d468f8375ba3f9ae2b7404fc265f37fbc2758f4fcf734e5",
    "verifier/finite.py": "44c50c925266b7b494763c4409f062e5117dccbb85d33ae04f21c72f8e4f487d",
    "verifier/folded.py": "fb8eb01edf1bf7fa6bb1d1b9173e697285da265583aa1b63b424417d75d6ad80",
    "verifier/ordinary.py": "190be688d0b55afd2cfa9a0b24af28ee6931163319488442a1a570c8b5230410",
    "verifier/ordinary_inclusion.py": "61cc75cfb614cb1af8c6b6b782efb616c9e637e1e453b362c57f0807a28823da",
    "verifier/ordinary_selberg.py": "e9fbdb91aeaa530a5c43f8fd1ba6ad7f8315c85148e5072b3fb80cf556f7e3f5",
    "verifier/selberg_low.py": "e6e61eac4645c627eb8f8acab4c8ec0f36ee74e34bf3e64061a485b2a633769f",
    "verifier/smoothing.py": "60a95b1826dd9e68c573360977484e289ef5b7fb56446c5e1b43319378fe1a75",
    "verifier/spectral.py": "5fcbdca377030fe79592b125e1eea576499b1b627ec5afc7d7d9ef563426dc0a",
    "verify.py": "ff3b3790a164c163fb1da0499f553cad427cfb7514cea194e111a80e50a10a1f"
}
PINNED_MANIFEST_SHA256 = 'e51d275b791172633fa7fb9f477331c4355d2f0963c13a7795f71dc5fdef5a2a'


class ValidationError(ValueError):
    """A source pin, record, or exact certificate invariant was violated."""


def require(condition: bool, message: str) -> None:
    # Not an assert: validation must remain active under python -O as well.
    if not condition:
        raise ValidationError(message)


RATIONAL = re.compile(r"[+-]?(?:\d+/[1-9]\d*|\d+(?:\.\d*)?|\.\d+)")
FIXED9 = re.compile(r"-?\d+\.\d{9}")
HEADER = re.compile(
    r"\[(?P<label_lo>\d+\.\d{3}),(?P<label_hi>\d+\.\d{3})\] "
    r"logz=(?P<logz>\d+\.\d{4}) logy=(?P<logy>\d+\.\d{4}) "
    r"K_-= (?P<capacity>\d+) Vlo=(?P<volume>-?\d+\.\d{9}) "
    r"lower=(?P<lower>-?\d+\.\d{9}) half-upper=(?P<half_upper>-?\d+\.\d{9}) "
    r"squares=(?P<squares>-?\d+\.\d{9}) end=(?P<end>-?\d+\.\d{9}) "
    r"switch budget=(?P<budget>-?\d+\.\d{9})"
)
OPTION = re.compile(
    r"  theta=(?P<theta>\S+) cutoff=(?P<cutoff>\S+) "
    r"main<=(?P<main>-?\d+\.\d{9}) remainder<=(?P<remainder>-?\d+\.\d{9}) "
    r"endpoint<=(?P<endpoint>-?\d+\.\d{9}) net>=(?P<net>-?\d+\.\d{9})"
    r"(?P<extras>(?: [a-z_]+=[^\s=]+)*)"
)


def rational(text: str) -> Fraction:
    require(isinstance(text, str) and RATIONAL.fullmatch(text) is not None,
            f"Invalid exact rational: {text!r}")
    return Fraction(text)


def fraction_data(value: Fraction) -> dict[str, int]:
    return {"numerator": value.numerator, "denominator": value.denominator}


def scaled_integer(value: Fraction, scale: int) -> int:
    result = value * scale
    require(result.denominator == 1, f"{value} does not lie on the 1/{scale} grid")
    return result.numerator


def fixed_units(text: str) -> int:
    require(FIXED9.fullmatch(text) is not None, f"Not a nine-decimal bound: {text!r}")
    return scaled_integer(rational(text), BUDGET_SCALE)


def decimal_label(value: Fraction, places: int) -> str:
    """Exact nearest/ties-to-even display formatting; no binary floating point.

    Cell endpoints in the pinned source are dyadic and exactly representable
    by binary64, so this also matches the upstream three-decimal labels.
    These labels are only checked; the rational endpoints remain authoritative.
    """
    scale = 10**places
    whole, residue = divmod(abs(value.numerator) * scale, value.denominator)
    if 2 * residue > value.denominator or (2 * residue == value.denominator and whole % 2):
        whole += 1
    integer, fractional = divmod(whole, scale)
    return f"{'-' if value < 0 else ''}{integer}.{fractional:0{places}d}"


def units_text(value: int) -> str:
    integer, fractional = divmod(abs(value), BUDGET_SCALE)
    return f"{'-' if value < 0 else ''}{integer}.{fractional:09d}"


def manifest_digest(manifest: dict[str, str]) -> str:
    lines = "".join(f"{digest}  {name}\n" for name, digest in sorted(manifest.items()))
    return hashlib.sha256(lines.encode("utf-8")).hexdigest()


def validate_source(source: Path) -> dict[str, str]:
    require(source.is_dir(), f"Source directory is missing: {source}")
    require(manifest_digest(PINNED_SHA256) == PINNED_MANIFEST_SHA256,
            "The embedded SHA256 pin table is inconsistent")
    actual = {p.relative_to(source).as_posix(): p for p in source.rglob("*") if p.is_file()}
    require(set(actual) == set(PINNED_SHA256),
            f"Source inventory differs: missing={sorted(set(PINNED_SHA256) - set(actual))}; "
            f"unexpected={sorted(set(actual) - set(PINNED_SHA256))}")
    observed = {}
    for name, expected in sorted(PINNED_SHA256.items()):
        require(not actual[name].is_symlink(), f"Refusing source symlink: {name}")
        digest = hashlib.sha256(actual[name].read_bytes()).hexdigest()
        require(digest == expected, f"Source SHA256 mismatch: {name}")
        observed[name] = digest
    require(manifest_digest(observed) == PINNED_MANIFEST_SHA256, "Source manifest mismatch")
    return observed


def parse_command(command: str) -> dict[str, Any]:
    try:
        args = shlex.split(command)
    except ValueError as error:
        raise ValidationError(f"Invalid command quoting: {error}") from error
    require(len(args) >= 8 and args[:4] == ["python", "-B", "spectral.py", "--cover"],
            "Command must begin with python -B spectral.py --cover")
    start, end = rational(args[4]), rational(args[5])
    parameters: dict[str, list[str]] = {"--cover": args[4:6]}
    current = None
    for token in args[6:]:
        if token.startswith("--"):
            require(re.fullmatch(r"--[a-z][a-z-]*", token) is not None,
                    f"Invalid option name: {token}")
            require(token not in parameters, f"Duplicate command option: {token}")
            current = token
            parameters[current] = []
        else:
            require(current is not None, f"Stray command argument: {token}")
            parameters[current].append(token)
    require(len(parameters.get("--width", [])) == 1, "Exactly one --width is required")
    width = rational(parameters["--width"][0])
    require(start < end and width > 0, "Invalid cover endpoints or nonpositive width")
    require(bool(parameters.get("--theta")), "A nonempty --theta list is required")
    thetas = [rational(t) for t in parameters["--theta"]]
    require(all(t > 0 for t in thetas), "Nonpositive theta parameter")
    require(len(set(thetas)) == len(thetas), "Duplicate theta parameter")
    if "--separate-levels" in parameters:
        require(parameters["--separate-levels"] == [], "--separate-levels takes no values")
    labels = [decimal_label(t, 4) for t in sorted(thetas)]
    require(len(set(labels)) == len(labels), "Theta display labels are ambiguous")
    return {"command": command, "argv": args, "parameters": parameters,
            "start": start, "end": end, "width": width, "theta_labels": labels}


def command_intervals(parsed: dict[str, Any]) -> list[tuple[Fraction, Fraction]]:
    left, end, width = parsed["start"], parsed["end"], parsed["width"]
    cells = []
    while left < end:
        right = min(left + width, end)
        cells.append((left, right))
        left = right
    return cells


def parse_option(line: str, line_number: int, budget: int) -> dict[str, Any]:
    match = OPTION.fullmatch(line)
    require(match is not None, f"Malformed option at source line {line_number}: {line!r}")
    values = match.groupdict()
    extras = {}
    for token in values["extras"].split():
        key, value = token.split("=", 1)
        require(key not in extras, f"Duplicate option field {key} at line {line_number}")
        require(key in {"double", "hybrid", "full", "levels"}, f"Unknown option field: {key}")
        extras[key] = value
    for key in {"double", "hybrid", "full"} & extras.keys():
        require(extras[key].isascii() and extras[key].isdigit(), f"Invalid {key} count")
    bounds = {key: fixed_units(values[key]) for key in ("main", "remainder", "endpoint", "net")}
    require(all(bounds[key] >= 0 for key in ("main", "remainder", "endpoint")),
            f"Negative upper bound at source line {line_number}")
    cutoffs = [rational(item) for item in values["cutoff"].split(",")]
    require(all(c >= 0 for c in cutoffs), "Negative cutoff label")
    if values["theta"] == "mixed":
        require("levels" in extras, "Mixed option lacks levels")
        levels = extras["levels"].split(",")
        require(len(levels) == len(cutoffs) and len(levels) > 0, "Mixed cutoff/levels mismatch")
        for level in levels:
            rational(level)
    else:
        rational(values["theta"])
        require(len(cutoffs) == 1 and "levels" not in extras,
                "Ordinary theta option must have one cutoff and no mixed levels")
    margin = budget - bounds["main"] - bounds["remainder"] - bounds["endpoint"]
    # Also perform the selection arithmetic as independent exact Fractions.
    qmargin = (Fraction(budget, BUDGET_SCALE) - rational(values["main"])
               - rational(values["remainder"]) - rational(values["endpoint"]))
    require(qmargin == Fraction(margin, BUDGET_SCALE), "Fraction/integer margin mismatch")
    return {"source_line": line_number, "raw": line, "theta": values["theta"],
            "cutoff": values["cutoff"], "extra_fields": extras,
            "printed": {key: values[key] for key in ("main", "remainder", "endpoint", "net")},
            "units": bounds, "margin_units": margin, "margin_exact": fraction_data(qmargin)}


def parse_run(parsed: dict[str, Any], log_text: str, number: int) -> dict[str, Any]:
    lines = log_text.splitlines()
    require(len(lines) >= 5, f"Run {number:03d}: incomplete log")
    require(lines[0] == "> " + parsed["command"], f"Run {number:03d}: command echo mismatch")
    require(lines[-1] == "exit 0", f"Run {number:03d}: exit status mismatch")
    body = [(i + 1, s) for i, s in enumerate(lines) if i not in (0, len(lines) - 1) and s != ""]
    intervals = command_intervals(parsed)
    cells = []
    cursor = 0
    for index, (left, right) in enumerate(intervals):
        require(cursor < len(body), f"Run {number:03d}: missing cell {index + 1}")
        line_number, header = body[cursor]
        match = HEADER.fullmatch(header)
        require(match is not None, f"Run {number:03d}: malformed header at line {line_number}")
        fields = match.groupdict()
        require((fields["label_lo"], fields["label_hi"]) ==
                (decimal_label(left, 3), decimal_label(right, 3)),
                f"Run {number:03d}: endpoint label mismatch at line {line_number}")
        budget = fixed_units(fields["budget"])
        cursor += 1
        options = []
        while cursor < len(body) and body[cursor][1].startswith("  theta="):
            option_line, option_text = body[cursor]
            options.append(parse_option(option_text, option_line, budget))
            cursor += 1
        require(bool(options), f"Run {number:03d}: empty option list at cell {index + 1}")
        expected_labels = parsed["theta_labels"] + (
            ["mixed"] if "--separate-levels" in parsed["parameters"] else [])
        require([o["theta"] for o in options] == expected_labels,
                f"Run {number:03d}: missing, duplicate, reordered, or unexpected theta options")
        if options[-1]["theta"] == "mixed":
            require(all(level in parsed["theta_labels"]
                        for level in options[-1]["extra_fields"]["levels"].split(",")),
                    f"Run {number:03d}: mixed level absent from command theta list")
        selected = max(range(len(options)), key=lambda i: options[i]["margin_units"])
        require(options[selected]["margin_units"] > 0,
                f"Run {number:03d}: nonpositive printed margin at cell {index + 1}")
        require(options[selected]["units"]["net"] > 0,
                f"Run {number:03d}: selected option has nonpositive reported net")
        require(max(o["units"]["net"] for o in options) > 0,
                f"Run {number:03d}: no positive reported net")
        # True exact endpoints are reconstructed above, never parsed from labels.
        cells.append({"run": number, "run_cell_index": index + 1,
                      "source_line": line_number, "header": header,
                      "left": fraction_data(left), "right": fraction_data(right),
                      "budget_printed": fields["budget"], "budget_units": budget,
                      "options": options, "selected_option_index": selected,
                      "selected_margin_units": options[selected]["margin_units"],
                      "best_reported_net_units": max(o["units"]["net"] for o in options)})
    minimum_net = min(c["best_reported_net_units"] for c in cells)
    expected_summary = (f"PASS [{parsed['argv'][4]}, {parsed['argv'][5]}] on {len(cells)} closed cells. "
                        f"Minimum margin {units_text(minimum_net)}.")
    require(cursor + 2 == len(body), f"Run {number:03d}: missing or unexpected trailing records")
    require(body[cursor][1] == expected_summary, f"Run {number:03d}: PASS summary mismatch")
    elapsed = body[cursor + 1][1]
    require(re.fullmatch(r"elapsed \d+(?:\.\d+)?s", elapsed) is not None,
            f"Run {number:03d}: malformed elapsed label")
    return {"number": number, "command": parsed["command"], "argv": parsed["argv"],
            "parameters": parsed["parameters"], "left": fraction_data(parsed["start"]),
            "right": fraction_data(parsed["end"]), "width": fraction_data(parsed["width"]),
            "log": f"runs/{number:03d}.log", "summary": expected_summary,
            "elapsed_label": elapsed, "cells": cells}


def from_fraction_data(value: dict[str, int]) -> Fraction:
    require(isinstance(value, dict) and set(value) == {"numerator", "denominator"},
            "Invalid rational endpoint object")
    require(type(value["numerator"]) is int and type(value["denominator"]) is int
            and value["denominator"] > 0, "Rational endpoint must use exact integers")
    result = Fraction(value["numerator"], value["denominator"])
    require(fraction_data(result) == value, "Endpoint is not in canonical reduced form")
    return result


def build_document(source: Path) -> dict[str, Any]:
    hashes = validate_source(source)
    commands = (source / "commands.txt").read_text(encoding="utf-8").splitlines()
    require(len(commands) == EXPECTED_RUNS, f"Expected {EXPECTED_RUNS} commands")
    expected_logs = {f"{i:03d}.log" for i in range(1, EXPECTED_RUNS + 1)}
    require({p.name for p in (source / "runs").iterdir()} == expected_logs,
            "Commands/runs one-to-one inventory mismatch")
    runs, cells, endpoints = [], [], []
    cursor = START
    for number, command in enumerate(commands, 1):
        parsed = parse_command(command)
        require(parsed["start"] == cursor, f"Gap or overlap before run {number:03d}")
        run = parse_run(parsed, (source / "runs" / f"{number:03d}.log").read_text(encoding="utf-8"), number)
        for cell in run["cells"]:
            left, right = from_fraction_data(cell["left"]), from_fraction_data(cell["right"])
            require(left == cursor and left < right, "Exact cell adjacency/order violation")
            cursor = right
            endpoints.extend((left, right))
            cell["global_index"] = len(cells) + 1
            cells.append(cell)
        runs.append(run)
    require(cursor == END, f"Expected terminal endpoint {END}; got {cursor}")
    require(len(cells) == EXPECTED_CELLS, f"Expected {EXPECTED_CELLS} cells; got {len(cells)}")
    option_count = sum(len(c["options"]) for c in cells)
    require(option_count == EXPECTED_OPTIONS, f"Expected {EXPECTED_OPTIONS} complete options")
    denominators = sorted({q.denominator for q in endpoints})
    endpoint_scale = math.lcm(*denominators)
    require(endpoint_scale == EXPECTED_ENDPOINT_SCALE,
            f"Unexpected endpoint denominator LCM: {endpoint_scale}")
    for cell in cells:
        cell["lo"] = scaled_integer(from_fraction_data(cell["left"]), endpoint_scale)
        cell["hi"] = scaled_integer(from_fraction_data(cell["right"]), endpoint_scale)
    weakest = min(cells, key=lambda c: c["selected_margin_units"])
    return {"schema_version": 1,
            "scope": "Recorded printed bounds only; not a proof of analytic estimates or Goldbach.",
            "upstream_commit": PINNED_COMMIT, "source_sha256": hashes,
            "source_manifest_sha256": PINNED_MANIFEST_SHA256,
            "source_manifest_format": "UTF-8 sorted lines: sha256 + two spaces + relative path + LF",
            "endpoint_scale": endpoint_scale, "value_scale": BUDGET_SCALE,
            "endpoint_denominators": denominators,
            "selection_rule": "First maximum of budget-main-remainder-endpoint, strictly positive; never maximum net.",
            "indexing": "Option indices are zero-based; run and cell indices are one-based.",
            "counts": {"runs": len(runs), "cells": len(cells), "options": option_count,
                       "mixed_options": sum(o["theta"] == "mixed" for c in cells for o in c["options"]),
                       "selected_mixed_options": sum(c["options"][c["selected_option_index"]]["theta"] == "mixed" for c in cells)},
            "coverage": {"left": fraction_data(START), "right": fraction_data(END),
                         "lo": scaled_integer(START, endpoint_scale), "hi": scaled_integer(END, endpoint_scale)},
            "minimum_selected_margin_units": weakest["selected_margin_units"],
            "minimum_selected_margin_exact": fraction_data(Fraction(weakest["selected_margin_units"], BUDGET_SCALE)),
            "minimum_reported_net_units": min(c["best_reported_net_units"] for c in cells),
            "weakest_cell": {"run": weakest["run"], "run_cell_index": weakest["run_cell_index"],
                             "global_index": weakest["global_index"], "left": weakest["left"], "right": weakest["right"],
                             "selected_option_index": weakest["selected_option_index"]},
            "runs": runs}


def validate_document(document: dict[str, Any], source: Path) -> None:
    """Re-extract pinned sources and reject any JSON mismatch, including types.

    Comparing canonical JSON rather than Python object equality is intentional:
    Python otherwise treats True, 1 and 1.0 as equal. No such coercion is allowed.
    """
    expected = build_document(source)
    require(json.dumps(document, sort_keys=True, ensure_ascii=True, allow_nan=False) ==
            json.dumps(expected, sort_keys=True, ensure_ascii=True, allow_nan=False),
            "Certificate differs from exact extraction of the pinned source")


def render_lean(document: dict[str, Any]) -> str:
    lines = ["import Section4.Certificate", "", "/-!",
             "Generated by scripts/extract_certificates.py; data declarations only.",
             f"Pinned upstream commit: {PINNED_COMMIT}",
             f"Source manifest SHA256: {PINNED_MANIFEST_SHA256}",
             "Only the strongest positive printed four-bound difference is selected per cell.",
             "All options and exact rational endpoints remain in certificates.json.",
             "These data do not establish the underlying analytic estimates.",
             "-/", "", "namespace Section4", "",
             f"def endpointScale : Nat := {document['endpoint_scale']}",
             f"def valueScale : Nat := {document['value_scale']}", ""]
    names = []
    for run in document["runs"]:
        name = f"paperCellsRun{run['number']:03d}"
        names.append(name)
        lines.append(f"def {name} : List Cell := [")
        for index, cell in enumerate(run["cells"]):
            option = cell["options"][cell["selected_option_index"]]
            row = [cell["lo"], cell["hi"], cell["budget_units"], option["units"]["main"],
                   option["units"]["remainder"], option["units"]["endpoint"]]
            suffix = "," if index + 1 < len(run["cells"]) else ""
            lines.append("  ⟨" + ", ".join(map(str, row)) + "⟩" + suffix)
        lines.extend(["]", ""])
    lines.append("def paperCells : List Cell := List.flatten [")
    for index, name in enumerate(names):
        lines.append("  " + name + ("," if index + 1 < len(names) else ""))
    lines.extend(["]", "", "end Section4", ""])
    return "\n".join(lines)


def reject_float(text: str) -> Any:
    raise ValidationError(f"Floating-point or non-finite JSON number is forbidden: {text}")


def read_json(path: Path) -> dict[str, Any]:
    def pairs(items: list[tuple[str, Any]]) -> dict[str, Any]:
        result = {}
        for key, value in items:
            require(key not in result, f"Duplicate JSON key: {key}")
            result[key] = value
        return result
    return json.loads(path.read_text(encoding="utf-8"), parse_float=reject_float,
                      parse_constant=reject_float, object_pairs_hook=pairs)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, required=True, help="Pinned section-4 directory (read only)")
    parser.add_argument("--json", type=Path, required=True, help="Complete certificate JSON")
    parser.add_argument("--lean", type=Path, help="Optional CertificateData.lean output (data declarations only)")
    parser.add_argument("--check", action="store_true", help="Check existing outputs without changing them")
    args = parser.parse_args()
    try:
        source = args.source.resolve()
        outputs = [p.resolve() for p in (args.json, args.lean) if p is not None]
        require(len(outputs) == len(set(outputs)), "Output paths must be distinct")
        require(all(p != source and source not in p.parents for p in outputs),
                "Output files must not be written inside the read-only source tree")
        document = build_document(source)
        lean = render_lean(document)
        if args.check:
            existing = read_json(args.json)
            require(json.dumps(existing, sort_keys=True, ensure_ascii=True, allow_nan=False) ==
                    json.dumps(document, sort_keys=True, ensure_ascii=True, allow_nan=False),
                    "Certificate JSON differs from pinned exact extraction")
            if args.lean is not None:
                require(args.lean.read_text(encoding="utf-8") == lean, "Lean data differs from exact extraction")
        else:
            args.json.parent.mkdir(parents=True, exist_ok=True)
            args.json.write_text(json.dumps(document, indent=2, ensure_ascii=False, allow_nan=False) + "\n", encoding="utf-8")
            if args.lean is not None:
                args.lean.parent.mkdir(parents=True, exist_ok=True)
                args.lean.write_text(lean, encoding="utf-8")
        print(f"Source SHA256: PASS ({len(PINNED_SHA256)} files; manifest {PINNED_MANIFEST_SHA256})")
        print(f"{document['counts']['runs']} commands/runs; {document['counts']['cells']} contiguous cells; "
              f"{document['counts']['options']} complete options; coverage [43, 4600]")
        print(f"Endpoint denominators: {document['endpoint_denominators']}; LCM={document['endpoint_scale']}")
        print(f"Value scale: {document['value_scale']}")
        weak = document["weakest_cell"]
        print(f"Minimum selected printed margin: {units_text(document['minimum_selected_margin_units'])}; "
              f"run {weak['run']:03d} cell {weak['run_cell_index']}; "
              f"[{from_fraction_data(weak['left'])}, {from_fraction_data(weak['right'])}]")
        print(f"Minimum reported best net: {units_text(document['minimum_reported_net_units'])}")
        print("Mode: " + ("read-only output comparison PASS" if args.check else "generated JSON and requested Lean declarations"))
        print("Scope: printed numerical records only; Python is not a Lean kernel proof.")
    except (ValidationError, OSError, json.JSONDecodeError) as error:
        print(f"ERROR: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
