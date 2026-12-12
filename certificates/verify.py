#!/usr/bin/env python3
"""Recompute finite identities serially and compare the archived JSON bytes."""

import argparse
import gc
import hashlib
import json
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Checks require assertions. Disable Python optimization.")
if sys.version_info < (3, 10):
    raise SystemExit("Python 3.10 or newer is required.")
sys.dont_write_bytecode = True

from checks import colours, examples, multigraphs, spin_sums, transport, response, residual

SUITES = (colours, examples, multigraphs, spin_sums, transport, response, residual)
HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--save", type=Path, metavar="NEW_DIRECTORY",
                        help="also save the recomputed files in a new directory")
    args = parser.parse_args()
    if args.save is not None:
        args.save.mkdir(exist_ok=False)
    ok = True
    for suite in SUITES:
        name = suite.__name__.split(".")[-1] + ".json"
        result = suite.run()
        if result.get("status") != "passed":
            raise SystemExit(f"Check failed in {name}")
        data = (json.dumps(result, indent=2, allow_nan=False) + "\n").encode("utf-8")
        if args.save is not None:
            (args.save / name).write_bytes(data)
        reference = HERE / "results" / name
        match = reference.is_file() and data == reference.read_bytes()
        print("MATCH" if match else "DIFFERENT OR MISSING", name,
              hashlib.sha256(data).hexdigest(), flush=True)
        ok = ok and match
        gc.collect()
    if not ok:
        raise SystemExit("One or more outputs differ from the archived files.")
    print(f"All {len(SUITES)} checks reproduced the archived outputs.")


if __name__ == "__main__":
    main()
