"""Runs every check and stops at the first failure."""
import sys
import time

import comass
import hand_identities
import isolated_terminal
import normal_form
import quintic
import theorem_test
import witnesses

STEPS = [("needed for the proof: step 1, the quintic Phi", quintic), ("needed for the proof: step 2, the normal form", normal_form),
         ("needed for the proof: step 3, the comass determinants", comass),
         ("needed for the proof: step 4, five values of Phi", witnesses),
         ("double check: identities derived by hand", hand_identities),
         ("double check: components joined to at most three ends", isolated_terminal),
         ("double check: the theorems on random graphs", theorem_test)]

if __name__ == "__main__":
    if sys.flags.optimize:
        sys.exit("run without -O: the checks are assert statements")
    for title, module in STEPS:
        start = time.time()
        print(title, flush=True)
        module.main()
        print("  (%.1f s)" % (time.time() - start), flush=True)
    print("ALL CHECKS PASSED")
