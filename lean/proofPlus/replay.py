"""Export and replay all eight targets of the sharp edition with Lean 4.36."""

import argparse
import importlib.util
import os
from pathlib import Path
import re
import subprocess


HERE = Path(__file__).resolve().parent
common = HERE / "kernel_common.py"
if not common.exists():
    common = HERE.parent / "proof/replay.py"
spec = importlib.util.spec_from_file_location("kernel_common", common)
kernel = importlib.util.module_from_spec(spec)
spec.loader.exec_module(kernel)
kernel.TARGETS = (
    "PrimeGapChains.difference_boxes",
    "PrimeGapChains.difference_boxes_index_density",
    "PrimeGapChains.prime_gap_chains",
    "PrimeGapChains.prime_gap_chains_index_density",
    "PrimeGapChains.difference_boxes_sharp",
    "PrimeGapChains.difference_boxes_sharp_index_density",
    "PrimeGapChains.four_nodes",
    "PrimeGapChains.twenty_six_nodes",
)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path, nargs="?", default=HERE / "export.jsonl")
    parser.add_argument("--bin", type=Path, help="Lean 4.36.0 bin directory")
    parser.add_argument("--sha256", help="override the checksum in the .sha256 file")
    parser.add_argument("--export", nargs="?", const="JoinedProof",
                        choices=("JoinedProof", "PrimeGapChainsSharp"))
    parser.add_argument("--inspect-only", action="store_true")
    args = parser.parse_args()
    path = args.file.resolve()
    pin = path.with_suffix(".sha256")
    expected = args.sha256
    if args.export:
        if pin.exists():
            raise FileExistsError(pin)
        with path.open("xb") as stream:
            subprocess.run(
                [kernel.executable("leanexport", args.bin), args.export, "--", *kernel.TARGETS],
                stdout=stream, check=True, env=dict(os.environ, LEAN_NUM_THREADS="1"),
            )
    elif expected is None:
        expected = pin.read_text("ascii").strip()
    if expected is not None and not re.fullmatch(r"[0-9a-fA-F]{64}", expected):
        raise ValueError("Expected a 64-digit SHA256")
    checksum = kernel.inspect_export(path, expected)
    if args.export:
        with pin.open("x", encoding="ascii") as stream:
            stream.write(checksum + "\n")
    if not args.inspect_only:
        kernel.replay(path, args.bin)


if __name__ == "__main__":
    main()
