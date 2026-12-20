"""Stage the pinned lattice estimate under a module root disjoint from Ising."""

import io
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile
import tomllib

root = Path(__file__).resolve().parents[1]
repo = Path(sys.argv[1]) if len(sys.argv) > 1 else root.parent / "lattice-spin-system--lean"
libs = tomllib.loads((root / "lakefile.toml").read_text())["lean_lib"]
dest = root / next(lib["srcDir"] for lib in libs if lib["name"] == "MaximalCorrelation")
source = dest.name + ":research/maximal-correlation/output"
dest = dest / "MaximalCorrelation"
definition = "QFTInfra/LatticeMaximalCorrelation/Definition.lean"
archive = subprocess.check_output(
    ["git", "-C", repo, "archive", "--format=tar", source, "MaximalCorrelation", definition]
)
dest.parent.mkdir(parents=True, exist_ok=True)
with tempfile.TemporaryDirectory(dir=dest.parent) as tmp, tarfile.open(fileobj=io.BytesIO(archive)) as files:
    staged = Path(tmp) / "MaximalCorrelation"
    staged.mkdir()
    for entry in files:
        if not entry.isfile() or not entry.name.endswith(".lean"):
            continue
        data = files.extractfile(entry).read()
        data = data.replace(
            b"public import QFTInfra.LatticeMaximalCorrelation.Definition\n",
            b"public import MaximalCorrelation.Definition\n",
        )
        with (staged / Path(entry.name).name).open("xb") as out:
            out.write(data)
    if dest.exists():
        subprocess.run(["diff", "-qr", staged, dest], check=True)
    else:
        staged.rename(dest)
