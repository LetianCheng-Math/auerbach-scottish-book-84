"""Check the original research statement from the Scottish Book release in this project."""

from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from urllib.request import urlopen
import sys


REV = "3b3f0b51282389a4199d029e2d7769605f7503fe"
BASE = f"https://raw.githubusercontent.com/Functor-Foundation/scottish-book/{REV}/"
CHART = "FormalConjecturesForMathlib/LinearAlgebra/Projectivization/AffineChart.lean"
ENTRY = "FormalConjectures/ScottishBook/84.lean"


def read_source(name, digest):
    if len(sys.argv) == 2:
        data = (Path(sys.argv[1]) / name).read_bytes()
    else:
        with urlopen(BASE + name, timeout=30) as response:
            data = response.read()
    data = data.replace(b"\r\n", b"\n")
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"Unexpected content for {name} at {REV}")
    return data.decode("utf-8")


def main():
    chart = read_source(CHART, "dd3a06de1cd1b10275d2d595303a3511cabc33df02e6cb340f16245e89f35054")
    entry = read_source(ENTRY, "5fa348183c33e2a918db782ce0d967df33a8ee27a7752671a519d950f520bc59")
    # Keep the original affine chart, projective relation, and type of the theorem.
    defs = chart[chart.index("open scoped LinearAlgebra.Projectivization"):
                 chart.index("namespace Set.ProjectivelyEquivalent")]
    opening = entry[entry.index("namespace ScottishBook84"):entry.index("/-- Is a convex surface")]
    start = entry.index("theorem scottish_book_84 :")
    statement = entry[start:entry.index(":= by", start)]
    check = (
        chart[:chart.index("module\n")] + "import Auerbach.Ambient\n\nsection\n"
        + defs + "\nend\n\n" + opening + statement
        + ":= Auerbach.scottish_book_84_ambient\n\n"
        + "#print axioms scottish_book_84\nend ScottishBook84\n"
    )
    with TemporaryDirectory() as tmp:
        file = Path(tmp) / "Problem84.lean"
        file.write_text(check, encoding="utf-8")
        run(["lake", "env", "lean", str(file)], cwd=Path(__file__).resolve().parent, check=True)


if __name__ == "__main__":
    main()
