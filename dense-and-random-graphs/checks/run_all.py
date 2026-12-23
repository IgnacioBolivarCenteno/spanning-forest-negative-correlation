"""Runs every check and stops at the first failure. No package is needed besides the standard library."""
import sys
import time

import diagrams
import gap_formula
import identities
import other_statements
import reduction

STEPS = [("the coefficients of the gap formula (Theorem 2.2): exact values on nine families of graphs", gap_formula),
         ("the exact identities used in the proofs, on small random graphs", identities),
         ("pairs with a common end, and the spectral gap of the graph classes", other_statements),
         ("the expansion for sparser graphs (Section 8), in exact arithmetic", diagrams),
         ("the reduction (Section 10)", reduction)]

if __name__ == "__main__":
    if sys.flags.optimize:
        sys.exit("run without -O: the checks are assert statements")
    for title, module in STEPS:
        start = time.time()
        print(title, flush=True)
        module.main()
        print("  (%.1f s)" % (time.time() - start), flush=True)
    print("ALL CHECKS PASSED")
