"""Check the PrimeGapChains export and replay it in Lean's empty kernel."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess


TARGETS = (
    "PrimeGapChains.difference_boxes",
    "PrimeGapChains.difference_boxes_index_density",
    "PrimeGapChains.prime_gap_chains",
    "PrimeGapChains.prime_gap_chains_index_density",
)
AXIOMS = {("propext",), ("Classical", "choice"), ("Quot", "sound")}
ACCEPTED = b"Lean default kernel accepts the solution"


def inspect_export(path, expected_hash):
    """Read Lean 4.36's compact JSONL, retaining names but no proof expressions."""
    digest = hashlib.sha256()
    names = [()]
    axioms = set()
    wanted = {tuple(target.split(".")) for target in TARGETS}
    found = set()
    count = 0
    with path.open("rb") as stream:
        header = stream.readline()
        digest.update(header)
        meta = json.loads(header)["meta"]
        if meta["lean"]["version"] != "4.36.0" or meta["format"]["version"] != "3.1.0":
            raise ValueError("Expected Lean 4.36.0, export format 3.1.0")
        for line in stream:
            digest.update(line)
            if not line.startswith((b'{"in":', b'{"thm":', b'{"axiom":')):
                continue
            obj = json.loads(line)
            if "in" in obj:
                if obj["in"] != len(names):
                    raise ValueError("Nonconsecutive name index")
                part = obj.get("str", obj.get("num"))
                names.append(names[part["pre"]] + (part.get("str", part.get("i")),))
            elif "axiom" in obj:
                entry = obj["axiom"]
                name = names[entry["name"]]
                if name not in AXIOMS or entry["isUnsafe"] or name in axioms:
                    raise ValueError(f"Unexpected axiom {name}")
                axioms.add(name)
            else:
                count += 1
                entry = obj["thm"]
                name = names[entry["name"]]
                if name in wanted:
                    if name in found or entry["levelParams"] or "value" not in entry:
                        raise ValueError(f"Unexpected declaration {name}")
                    found.add(name)
    if found != wanted or axioms != AXIOMS:
        raise ValueError(f"Missing targets {wanted - found} or axioms {AXIOMS - axioms}")
    checksum = digest.hexdigest()
    if expected_hash is not None and checksum != expected_hash.lower():
        raise ValueError(f"SHA256 mismatch, got {checksum}")
    print(f"SHA256 {checksum}")
    print(f"{path.stat().st_size} bytes, {count} theorem entries")
    print("Targets", ", ".join(TARGETS))
    print("Axioms", ", ".join(sorted(".".join(name) for name in axioms)), flush=True)
    return checksum


def executable(name, bin_dir):
    if bin_dir is not None:
        return bin_dir.resolve() / (name + ".exe" if os.name == "nt" else name)
    result = shutil.which(name)
    if result is None:
        raise FileNotFoundError(f"{name} not found, supply --bin DIR")
    return result


def replay(path, bin_dir):
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    env["LEAN_NUM_THREADS"] = "1"
    print("LEAN_PATH unset, leanchecker --from-export", path.name, flush=True)
    result = subprocess.run(
        [executable("leanchecker", bin_dir), "--from-export", path.resolve()],
        stdout=subprocess.PIPE, env=env, cwd=path.resolve().parent,
    )
    # Lean checks the quotient constants after printing the acceptance line.
    if result.returncode != 0 or result.stdout.splitlines() != [ACCEPTED]:
        message = result.stdout.decode("utf-8", errors="replace")
        raise RuntimeError(f"leanchecker exit {result.returncode}, stdout {message!r}")
    print(ACCEPTED.decode("ascii"))
    print("leanchecker exit 0")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path, nargs="?", default=Path(__file__).with_name("export.jsonl"))
    parser.add_argument("--bin", type=Path, help="directory containing the Lean 4.36.0 tools")
    parser.add_argument("--sha256", help="override the checksum in the adjacent .sha256 file")
    parser.add_argument("--export", nargs="?", const="JoinedProof",
                        choices=("JoinedProof", "PrimeGapChains"), help="create a new export")
    parser.add_argument("--inspect-only", action="store_true", help="skip kernel replay")
    args = parser.parse_args()
    path = args.file.resolve()
    pin = path.with_suffix(".sha256")
    expected = args.sha256
    if args.export:
        if path.exists() or pin.exists():
            raise FileExistsError("Choose a new output name for this export")
        with path.open("xb") as stream:
            subprocess.run(
                [executable("leanexport", args.bin), args.export, "--", *TARGETS],
                stdout=stream, check=True, env=dict(os.environ, LEAN_NUM_THREADS="1"),
            )
    elif expected is None:
        expected = pin.read_text("ascii").strip()
    if expected is not None and not re.fullmatch(r"[0-9a-fA-F]{64}", expected):
        raise ValueError("Expected a 64-digit SHA256")
    checksum = inspect_export(path, expected)
    if args.export:
        with pin.open("x", encoding="ascii") as stream:
            stream.write(checksum + "\n")
    if not args.inspect_only:
        replay(path, args.bin)


if __name__ == "__main__":
    main()
