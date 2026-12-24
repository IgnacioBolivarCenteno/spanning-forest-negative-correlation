"""Runs every check in its own process and stops at the first failure."""
import subprocess
import sys
import time
from pathlib import Path

STEPS = [("needed for the proof: step 1, the explicit form of the gap", "gap_form.py"),
         ("needed for the proof: step 2, the star formula for every number of leaves", "star.py"),
         ("needed for the proof: step 3, the triangle", "triangle.py"),
         ("double check: statements proved by hand", "double_check.py")]

if __name__ == "__main__":
    for title, program in STEPS:
        start = time.time()
        print(title, flush=True)
        if subprocess.run([sys.executable, str(Path(__file__).parent / program)]).returncode != 0:
            sys.exit("CHECK FAILED: " + program)
        print("  (%.1f s)" % (time.time() - start), flush=True)
    print("ALL CHECKS PASSED")
