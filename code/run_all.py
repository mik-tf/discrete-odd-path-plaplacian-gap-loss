"""Master reproduction entry point (MT-80): runs Python verification and C99 selftest."""
import os
import subprocess
import sys
from pathlib import Path

CODE_DIR = Path(__file__).resolve().parent


def main():
    py = sys.executable
    steps = [
        ("verify_odd_paths", [py, "-B", str(CODE_DIR / "verify_odd_paths.py")]),
        ("c99_certifier", ["bash", str(CODE_DIR / "build_c99.sh")]),
    ]
    for name, cmd in steps:
        print(f"=== Running {name} ===", flush=True)
        r = subprocess.run(cmd, cwd=str(CODE_DIR))
        if r.returncode != 0:
            print(f"FAIL: {name} exited {r.returncode}", file=sys.stderr)
            return r.returncode
    print("ALL PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
