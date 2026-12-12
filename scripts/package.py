"""Check the local proof snapshot and create the portable source archive.

Run after the build, verification, experiments, and typesetting. Local Lean
installations and caches are intentionally absent from the archive.
"""
from hashlib import sha256
from pathlib import Path
import re
import zipfile

ROOT = Path(__file__).resolve().parents[1]
ROOT_FILES = (".gitattributes", ".gitignore", "README.md", "PRIOR_ART.md",
              "PROOF.zh.md", "lean-toolchain", "lakefile.toml", "lake-manifest.json",
              "SymmetricFour.lean", "Audit.lean", "output/pdf/SymmetricFour.pdf")
TREES = ("SymmetricFour", "paper", "scripts", "third_party", "research", "logs")


def log(name):
    return (ROOT / "logs" / name).read_text(encoding="utf-8-sig")


def digest(data):
    return sha256(data).hexdigest()


def main():
    paths = [ROOT / n for n in ROOT_FILES]
    for base in TREES:
        for p in sorted((ROOT / base).rglob("*")):
            if p.is_file() and "__pycache__" not in p.parts and p.suffix != ".pyc":
                if p.is_symlink() or ROOT not in p.resolve().parents:
                    raise ValueError(p)
                paths.append(p)
    data = {p.relative_to(ROOT).as_posix(): p.read_bytes() for p in paths}
    build = log("build.log")
    checksums = {n: h for h, n in re.findall(r"^([0-9a-f]{64}) (.+\.lean)$", build, re.M)}
    for name, blob in data.items():
        if name.endswith(".lean") and checksums.get(name) != digest(blob):
            raise ValueError("source differs from build log, rerun verify.py first: " + name)
    for file in ("build.log", "axioms.log", "kernel.log", "latex.log"):
        if "Exit code 0" not in log(file) or re.search(r"Exit code (?!0\b)", log(file)):
            raise ValueError("missing successful log: " + file)
    if "Build completed successfully" not in build or "replaying SymmetricFour" not in log("kernel.log"):
        raise ValueError("verification is incomplete")
    if "reported dependency lists passed" not in log("axioms.log"):
        raise ValueError("expected the axiom audit to pass")
    hashes = []
    for file in ("experiments.txt", "review_check.txt"):
        hashes.append(re.search(r"coefficients ([0-9a-f]{64})", log(file)).group(1))
    if hashes[0] != hashes[1]:
        raise ValueError("independent coefficient checks disagree")
    data["SHA256SUMS"] = "".join(f"{digest(b)}  {n}\n" for n, b in sorted(data.items())).encode()
    archive = ROOT / "SymmetricFour.zip"
    with zipfile.ZipFile(archive, "w", compression=zipfile.ZIP_DEFLATED) as out:
        for name, blob in sorted(data.items()):
            out.writestr("SymmetricFour/" + name, blob)
    with zipfile.ZipFile(archive) as out:
        if out.testzip() is not None or len(out.namelist()) != len(data):
            raise ValueError("zip validation failed")
        for name, blob in data.items():
            if out.read("SymmetricFour/" + name) != blob:
                raise ValueError("archive content mismatch for " + name)
    print(f"Verified {len(data)} entries in {archive.name}")
    print("SHA-256", digest(archive.read_bytes()))


if __name__ == "__main__":
    main()
