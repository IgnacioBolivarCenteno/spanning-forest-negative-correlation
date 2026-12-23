"""Runs every check and stops at the first failure."""
import sys
import time

import certificate
import identity_test
import moves_test
import partitions
import path_identity
import theorem_test
import weights

STEPS = [("needed for the proof: part 1, the path identity on a finite list of graphs", path_identity),
         ("needed for the proof: part 2, set partitions of a path", partitions),
         ("needed for the proof: part 3, two identities for the polynomial D", weights),
         ("needed for the proof: part 4, the certificate for D >= 0", certificate),
         ("double check: the identities on random weighted graphs", identity_test),
         ("double check: the moves of Lemma 4.2, one by one", moves_test),
         ("double check: the theorems on random weighted graphs", theorem_test)]

if __name__ == "__main__":
    if sys.flags.optimize:
        sys.exit("run without -O: the checks are assert statements")
    for title, module in STEPS:
        start = time.time()
        print(title, flush=True)
        module.main()
        print("  (%.1f s)" % (time.time() - start), flush=True)
    print("ALL CHECKS PASSED")
