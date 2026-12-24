import Stars.BaseCases.OneLeaf

/-!
# The table with two leaves, entries sorted by the hub spokes

The entries were written out by a program; Lean checks every identity.
-/

open KGW
namespace Stars

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def y0_0 (a b : Fin 4 → ℝ) : ℝ := a 0 ^ 2 * a 1 * a 2 * b 3 ^ 2 + a 0 ^ 2 * a 1 * a 2 * b 3 + a 0 ^ 2 * a 1 * a 3 *
      b 2 ^ 2 + a 0 ^ 2 * a 1 * a 3 * b 2 + a 0 ^ 2 * a 1 * b 2 ^ 2 * b 3 + a 0 ^ 2 * a 1 * b 2 * b 3 ^ 2 + a 0 ^ 2
      * a 1 * b 2 * b 3 + a 0 ^ 2 * a 2 * a 3 * b 1 ^ 2 + a 0 ^ 2 * a 2 * a 3 * b 1 + a 0 ^ 2 * a 2 * b 1 ^ 2 * b 3
      + a 0 ^ 2 * a 2 * b 1 * b 3 ^ 2 + a 0 ^ 2 * a 2 * b 1 * b 3 + a 0 ^ 2 * a 3 * b 1 ^ 2 * b 2 + a 0 ^ 2 * a 3 *
      b 1 * b 2 ^ 2 + a 0 ^ 2 * a 3 * b 1 * b 2 + a 0 ^ 2 * b 1 ^ 2 * b 2 * b 3 + a 0 ^ 2 * b 1 * b 2 ^ 2 * b 3 + a
      0 ^ 2 * b 1 * b 2 * b 3 ^ 2 + a 0 ^ 2 * b 1 * b 2 * b 3 + a 0 * a 1 ^ 2 * a 2 * b 3 ^ 2 + a 0 * a 1 ^ 2 * a 2
      * b 3 + a 0 * a 1 ^ 2 * a 3 * b 2 ^ 2 + a 0 * a 1 ^ 2 * a 3 * b 2 + a 0 * a 1 ^ 2 * b 2 ^ 2 * b 3 + a 0 * a 1
      ^ 2 * b 2 * b 3 ^ 2 + a 0 * a 1 ^ 2 * b 2 * b 3 + a 0 * a 1 * a 2 ^ 2 * b 3 ^ 2 + a 0 * a 1 * a 2 ^ 2 * b 3 -
      2 * a 0 * a 1 * a 2 * a 3 * b 0 * b 1 - 2 * a 0 * a 1 * a 2 * a 3 * b 0 * b 2 - 2 * a 0 * a 1 * a 2 * a 3 * b
      0 * b 3 - 2 * a 0 * a 1 * a 2 * a 3 * b 1 * b 2 - 2 * a 0 * a 1 * a 2 * a 3 * b 1 * b 3 - 2 * a 0 * a 1 * a 2
      * a 3 * b 2 * b 3 - 2 * a 0 * a 1 * a 2 * b 0 * b 1 * b 3 - 2 * a 0 * a 1 * a 2 * b 0 * b 2 * b 3 + a 0 * a 1
      * a 2 * b 0 * b 3 - 2 * a 0 * a 1 * a 2 * b 1 * b 2 * b 3 + a 0 * a 1 * a 2 * b 1 * b 3 + a 0 * a 1 * a 2 * b
      2 * b 3 + a 0 * a 1 * a 2 * b 3 ^ 2 + a 0 * a 1 * a 2 * b 3 + a 0 * a 1 * a 3 ^ 2 * b 2 ^ 2 + a 0 * a 1 * a 3
      ^ 2 * b 2 - 2 * a 0 * a 1 * a 3 * b 0 * b 1 * b 2 - 2 * a 0 * a 1 * a 3 * b 0 * b 2 * b 3 + a 0 * a 1 * a 3 *
      b 0 * b 2 - 2 * a 0 * a 1 * a 3 * b 1 * b 2 * b 3 + a 0 * a 1 * a 3 * b 1 * b 2 + a 0 * a 1 * a 3 * b 2 ^ 2 +
      a 0 * a 1 * a 3 * b 2 * b 3 + a 0 * a 1 * a 3 * b 2 - 2 * a 0 * a 1 * b 0 * b 1 * b 2 * b 3 + a 0 * a 1 * b 0
      * b 2 * b 3 + a 0 * a 1 * b 1 * b 2 * b 3 + a 0 * a 1 * b 2 ^ 2 * b 3 + a 0 * a 1 * b 2 * b 3 ^ 2 + a 0 * a 1
      * b 2 * b 3 + a 0 * a 2 ^ 2 * a 3 * b 1 ^ 2 + a 0 * a 2 ^ 2 * a 3 * b 1 + a 0 * a 2 ^ 2 * b 1 ^ 2 * b 3 + a 0
      * a 2 ^ 2 * b 1 * b 3 ^ 2 + a 0 * a 2 ^ 2 * b 1 * b 3 + a 0 * a 2 * a 3 ^ 2 * b 1 ^ 2 + a 0 * a 2 * a 3 ^ 2 *
      b 1 - 2 * a 0 * a 2 * a 3 * b 0 * b 1 * b 2 - 2 * a 0 * a 2 * a 3 * b 0 * b 1 * b 3 + a 0 * a 2 * a 3 * b 0 *
      b 1 + a 0 * a 2 * a 3 * b 1 ^ 2 - 2 * a 0 * a 2 * a 3 * b 1 * b 2 * b 3 + a 0 * a 2 * a 3 * b 1 * b 2 + a 0 *
      a 2 * a 3 * b 1 * b 3 + a 0 * a 2 * a 3 * b 1 - 2 * a 0 * a 2 * b 0 * b 1 * b 2 * b 3 + a 0 * a 2 * b 0 * b 1
      * b 3 + a 0 * a 2 * b 1 ^ 2 * b 3 + a 0 * a 2 * b 1 * b 2 * b 3 + a 0 * a 2 * b 1 * b 3 ^ 2 + a 0 * a 2 * b 1
      * b 3 + a 0 * a 3 ^ 2 * b 1 ^ 2 * b 2 + a 0 * a 3 ^ 2 * b 1 * b 2 ^ 2 + a 0 * a 3 ^ 2 * b 1 * b 2 - 2 * a 0 *
      a 3 * b 0 * b 1 * b 2 * b 3 + a 0 * a 3 * b 0 * b 1 * b 2 + a 0 * a 3 * b 1 ^ 2 * b 2 + a 0 * a 3 * b 1 * b 2
      ^ 2 + a 0 * a 3 * b 1 * b 2 * b 3 + a 0 * a 3 * b 1 * b 2 + a 0 * b 1 ^ 2 * b 2 * b 3 + a 0 * b 1 * b 2 ^ 2 *
      b 3 + a 0 * b 1 * b 2 * b 3 ^ 2 + a 0 * b 1 * b 2 * b 3 + a 1 ^ 2 * a 2 * a 3 * b 0 ^ 2 + a 1 ^ 2 * a 2 * a 3
      * b 0 + a 1 ^ 2 * a 2 * b 0 ^ 2 * b 3 + a 1 ^ 2 * a 2 * b 0 * b 3 ^ 2 + a 1 ^ 2 * a 2 * b 0 * b 3 + a 1 ^ 2 *
      a 3 * b 0 ^ 2 * b 2 + a 1 ^ 2 * a 3 * b 0 * b 2 ^ 2 + a 1 ^ 2 * a 3 * b 0 * b 2 + a 1 ^ 2 * b 0 ^ 2 * b 2 * b
      3 + a 1 ^ 2 * b 0 * b 2 ^ 2 * b 3 + a 1 ^ 2 * b 0 * b 2 * b 3 ^ 2 + a 1 ^ 2 * b 0 * b 2 * b 3 + a 1 * a 2 ^ 2
      * a 3 * b 0 ^ 2 + a 1 * a 2 ^ 2 * a 3 * b 0 + a 1 * a 2 ^ 2 * b 0 ^ 2 * b 3 + a 1 * a 2 ^ 2 * b 0 * b 3 ^ 2 +
      a 1 * a 2 ^ 2 * b 0 * b 3 + a 1 * a 2 * a 3 ^ 2 * b 0 ^ 2 + a 1 * a 2 * a 3 ^ 2 * b 0 + a 1 * a 2 * a 3 * b 0
      ^ 2 - 2 * a 1 * a 2 * a 3 * b 0 * b 1 * b 2 - 2 * a 1 * a 2 * a 3 * b 0 * b 1 * b 3 + a 1 * a 2 * a 3 * b 0 *
      b 1 - 2 * a 1 * a 2 * a 3 * b 0 * b 2 * b 3 + a 1 * a 2 * a 3 * b 0 * b 2 + a 1 * a 2 * a 3 * b 0 * b 3 + a 1
      * a 2 * a 3 * b 0 + a 1 * a 2 * b 0 ^ 2 * b 3 - 2 * a 1 * a 2 * b 0 * b 1 * b 2 * b 3 + a 1 * a 2 * b 0 * b 1
      * b 3 + a 1 * a 2 * b 0 * b 2 * b 3 + a 1 * a 2 * b 0 * b 3 ^ 2 + a 1 * a 2 * b 0 * b 3 + a 1 * a 3 ^ 2 * b 0
      ^ 2 * b 2 + a 1 * a 3 ^ 2 * b 0 * b 2 ^ 2 + a 1 * a 3 ^ 2 * b 0 * b 2 + a 1 * a 3 * b 0 ^ 2 * b 2 - 2 * a 1 *
      a 3 * b 0 * b 1 * b 2 * b 3 + a 1 * a 3 * b 0 * b 1 * b 2 + a 1 * a 3 * b 0 * b 2 ^ 2 + a 1 * a 3 * b 0 * b 2
      * b 3 + a 1 * a 3 * b 0 * b 2 + a 1 * b 0 ^ 2 * b 2 * b 3 + a 1 * b 0 * b 2 ^ 2 * b 3 + a 1 * b 0 * b 2 * b 3
      ^ 2 + a 1 * b 0 * b 2 * b 3 + a 2 ^ 2 * a 3 * b 0 ^ 2 * b 1 + a 2 ^ 2 * a 3 * b 0 * b 1 ^ 2 + a 2 ^ 2 * a 3 *
      b 0 * b 1 + a 2 ^ 2 * b 0 ^ 2 * b 1 * b 3 + a 2 ^ 2 * b 0 * b 1 ^ 2 * b 3 + a 2 ^ 2 * b 0 * b 1 * b 3 ^ 2 + a
      2 ^ 2 * b 0 * b 1 * b 3 + a 2 * a 3 ^ 2 * b 0 ^ 2 * b 1 + a 2 * a 3 ^ 2 * b 0 * b 1 ^ 2 + a 2 * a 3 ^ 2 * b 0
      * b 1 + a 2 * a 3 * b 0 ^ 2 * b 1 + a 2 * a 3 * b 0 * b 1 ^ 2 - 2 * a 2 * a 3 * b 0 * b 1 * b 2 * b 3 + a 2 *
      a 3 * b 0 * b 1 * b 2 + a 2 * a 3 * b 0 * b 1 * b 3 + a 2 * a 3 * b 0 * b 1 + a 2 * b 0 ^ 2 * b 1 * b 3 + a 2
      * b 0 * b 1 ^ 2 * b 3 + a 2 * b 0 * b 1 * b 3 ^ 2 + a 2 * b 0 * b 1 * b 3 + a 3 ^ 2 * b 0 ^ 2 * b 1 * b 2 + a
      3 ^ 2 * b 0 * b 1 ^ 2 * b 2 + a 3 ^ 2 * b 0 * b 1 * b 2 ^ 2 + a 3 ^ 2 * b 0 * b 1 * b 2 + a 3 * b 0 ^ 2 * b 1
      * b 2 + a 3 * b 0 * b 1 ^ 2 * b 2 + a 3 * b 0 * b 1 * b 2 ^ 2 + a 3 * b 0 * b 1 * b 2

def y0_1 (a b : Fin 4 → ℝ) : ℝ := a 1 ^ 2 * a 2 * b 3 ^ 2 + a 1 ^ 2 * a 2 * b 3 + a 1 ^ 2 * a 3 * b 2 ^ 2 + a 1 ^ 2
      * a 3 * b 2 + a 1 ^ 2 * b 2 ^ 2 * b 3 + a 1 ^ 2 * b 2 * b 3 ^ 2 + a 1 ^ 2 * b 2 * b 3 + a 1 * a 2 ^ 2 * b 3 ^
      2 + a 1 * a 2 ^ 2 * b 3 - 2 * a 1 * a 2 * a 3 * b 1 * b 2 - 2 * a 1 * a 2 * a 3 * b 1 * b 3 - 2 * a 1 * a 2 *
      a 3 * b 2 * b 3 - 2 * a 1 * a 2 * b 1 * b 2 * b 3 + a 1 * a 2 * b 3 ^ 2 + a 1 * a 2 * b 3 + a 1 * a 3 ^ 2 * b
      2 ^ 2 + a 1 * a 3 ^ 2 * b 2 - 2 * a 1 * a 3 * b 1 * b 2 * b 3 + a 1 * a 3 * b 2 ^ 2 + a 1 * a 3 * b 2 + a 1 *
      b 2 ^ 2 * b 3 + a 1 * b 2 * b 3 ^ 2 + a 1 * b 2 * b 3 + a 2 ^ 2 * a 3 * b 1 ^ 2 + a 2 ^ 2 * a 3 * b 1 + a 2 ^
      2 * b 1 ^ 2 * b 3 + a 2 ^ 2 * b 1 * b 3 ^ 2 + a 2 ^ 2 * b 1 * b 3 + a 2 * a 3 ^ 2 * b 1 ^ 2 + a 2 * a 3 ^ 2 *
      b 1 + a 2 * a 3 * b 1 ^ 2 - 2 * a 2 * a 3 * b 1 * b 2 * b 3 + a 2 * a 3 * b 1 + a 2 * b 1 ^ 2 * b 3 + a 2 * b
      1 * b 3 ^ 2 + a 2 * b 1 * b 3 + a 3 ^ 2 * b 1 ^ 2 * b 2 + a 3 ^ 2 * b 1 * b 2 ^ 2 + a 3 ^ 2 * b 1 * b 2 + a 3
      * b 1 ^ 2 * b 2 + a 3 * b 1 * b 2 ^ 2 + a 3 * b 1 * b 2

def y0_2 (a b : Fin 4 → ℝ) : ℝ := a 0 ^ 2 * a 2 * b 3 ^ 2 + a 0 ^ 2 * a 2 * b 3 + a 0 ^ 2 * a 3 * b 2 ^ 2 + a 0 ^ 2
      * a 3 * b 2 + a 0 ^ 2 * b 2 ^ 2 * b 3 + a 0 ^ 2 * b 2 * b 3 ^ 2 + a 0 ^ 2 * b 2 * b 3 + a 0 * a 2 ^ 2 * b 3 ^
      2 + a 0 * a 2 ^ 2 * b 3 - 2 * a 0 * a 2 * a 3 * b 0 * b 2 - 2 * a 0 * a 2 * a 3 * b 0 * b 3 - 2 * a 0 * a 2 *
      a 3 * b 2 * b 3 - 2 * a 0 * a 2 * b 0 * b 2 * b 3 + a 0 * a 2 * b 3 ^ 2 + a 0 * a 2 * b 3 + a 0 * a 3 ^ 2 * b
      2 ^ 2 + a 0 * a 3 ^ 2 * b 2 - 2 * a 0 * a 3 * b 0 * b 2 * b 3 + a 0 * a 3 * b 2 ^ 2 + a 0 * a 3 * b 2 + a 0 *
      b 2 ^ 2 * b 3 + a 0 * b 2 * b 3 ^ 2 + a 0 * b 2 * b 3 + a 2 ^ 2 * a 3 * b 0 ^ 2 + a 2 ^ 2 * a 3 * b 0 + a 2 ^
      2 * b 0 ^ 2 * b 3 + a 2 ^ 2 * b 0 * b 3 ^ 2 + a 2 ^ 2 * b 0 * b 3 + a 2 * a 3 ^ 2 * b 0 ^ 2 + a 2 * a 3 ^ 2 *
      b 0 + a 2 * a 3 * b 0 ^ 2 - 2 * a 2 * a 3 * b 0 * b 2 * b 3 + a 2 * a 3 * b 0 + a 2 * b 0 ^ 2 * b 3 + a 2 * b
      0 * b 3 ^ 2 + a 2 * b 0 * b 3 + a 3 ^ 2 * b 0 ^ 2 * b 2 + a 3 ^ 2 * b 0 * b 2 ^ 2 + a 3 ^ 2 * b 0 * b 2 + a 3
      * b 0 ^ 2 * b 2 + a 3 * b 0 * b 2 ^ 2 + a 3 * b 0 * b 2

def y0_3 (a b : Fin 4 → ℝ) : ℝ := a 0 ^ 2 * a 1 * b 3 ^ 2 + a 0 ^ 2 * a 1 * b 3 + a 0 ^ 2 * a 3 * b 1 ^ 2 + a 0 ^ 2
      * a 3 * b 1 + a 0 ^ 2 * b 1 ^ 2 * b 3 + a 0 ^ 2 * b 1 * b 3 ^ 2 + a 0 ^ 2 * b 1 * b 3 + a 0 * a 1 ^ 2 * b 3 ^
      2 + a 0 * a 1 ^ 2 * b 3 - 2 * a 0 * a 1 * a 3 * b 0 * b 1 - 2 * a 0 * a 1 * a 3 * b 0 * b 3 - 2 * a 0 * a 1 *
      a 3 * b 1 * b 3 - 2 * a 0 * a 1 * b 0 * b 1 * b 3 + a 0 * a 1 * b 3 ^ 2 + a 0 * a 1 * b 3 + a 0 * a 3 ^ 2 * b
      1 ^ 2 + a 0 * a 3 ^ 2 * b 1 - 2 * a 0 * a 3 * b 0 * b 1 * b 3 + a 0 * a 3 * b 1 ^ 2 + a 0 * a 3 * b 1 + a 0 *
      b 1 ^ 2 * b 3 + a 0 * b 1 * b 3 ^ 2 + a 0 * b 1 * b 3 + a 1 ^ 2 * a 3 * b 0 ^ 2 + a 1 ^ 2 * a 3 * b 0 + a 1 ^
      2 * b 0 ^ 2 * b 3 + a 1 ^ 2 * b 0 * b 3 ^ 2 + a 1 ^ 2 * b 0 * b 3 + a 1 * a 3 ^ 2 * b 0 ^ 2 + a 1 * a 3 ^ 2 *
      b 0 + a 1 * a 3 * b 0 ^ 2 - 2 * a 1 * a 3 * b 0 * b 1 * b 3 + a 1 * a 3 * b 0 + a 1 * b 0 ^ 2 * b 3 + a 1 * b
      0 * b 3 ^ 2 + a 1 * b 0 * b 3 + a 3 ^ 2 * b 0 ^ 2 * b 1 + a 3 ^ 2 * b 0 * b 1 ^ 2 + a 3 ^ 2 * b 0 * b 1 + a 3
      * b 0 ^ 2 * b 1 + a 3 * b 0 * b 1 ^ 2 + a 3 * b 0 * b 1

def y0_4 (a b : Fin 4 → ℝ) : ℝ := a 0 ^ 2 * a 1 * b 2 ^ 2 + a 0 ^ 2 * a 1 * b 2 + a 0 ^ 2 * a 2 * b 1 ^ 2 + a 0 ^ 2
      * a 2 * b 1 + a 0 ^ 2 * b 1 ^ 2 * b 2 + a 0 ^ 2 * b 1 * b 2 ^ 2 + a 0 ^ 2 * b 1 * b 2 + a 0 * a 1 ^ 2 * b 2 ^
      2 + a 0 * a 1 ^ 2 * b 2 - 2 * a 0 * a 1 * a 2 * b 0 * b 1 - 2 * a 0 * a 1 * a 2 * b 0 * b 2 - 2 * a 0 * a 1 *
      a 2 * b 1 * b 2 - 2 * a 0 * a 1 * b 0 * b 1 * b 2 + a 0 * a 1 * b 2 ^ 2 + a 0 * a 1 * b 2 + a 0 * a 2 ^ 2 * b
      1 ^ 2 + a 0 * a 2 ^ 2 * b 1 - 2 * a 0 * a 2 * b 0 * b 1 * b 2 + a 0 * a 2 * b 1 ^ 2 + a 0 * a 2 * b 1 + a 0 *
      b 1 ^ 2 * b 2 + a 0 * b 1 * b 2 ^ 2 + a 0 * b 1 * b 2 + a 1 ^ 2 * a 2 * b 0 ^ 2 + a 1 ^ 2 * a 2 * b 0 + a 1 ^
      2 * b 0 ^ 2 * b 2 + a 1 ^ 2 * b 0 * b 2 ^ 2 + a 1 ^ 2 * b 0 * b 2 + a 1 * a 2 ^ 2 * b 0 ^ 2 + a 1 * a 2 ^ 2 *
      b 0 + a 1 * a 2 * b 0 ^ 2 - 2 * a 1 * a 2 * b 0 * b 1 * b 2 + a 1 * a 2 * b 0 + a 1 * b 0 ^ 2 * b 2 + a 1 * b
      0 * b 2 ^ 2 + a 1 * b 0 * b 2 + a 2 ^ 2 * b 0 ^ 2 * b 1 + a 2 ^ 2 * b 0 * b 1 ^ 2 + a 2 ^ 2 * b 0 * b 1 + a 2
      * b 0 ^ 2 * b 1 + a 2 * b 0 * b 1 ^ 2 + a 2 * b 0 * b 1

def y0_5 (a b : Fin 4 → ℝ) : ℝ := a 2 ^ 2 * b 3 ^ 2 + a 2 ^ 2 * b 3 - 2 * a 2 * a 3 * b 2 * b 3 + a 2 * b 3 ^ 2 + a
      2 * b 3 + a 3 ^ 2 * b 2 ^ 2 + a 3 ^ 2 * b 2 + a 3 * b 2 ^ 2 + a 3 * b 2

def y0_6 (a b : Fin 4 → ℝ) : ℝ := a 1 ^ 2 * b 3 ^ 2 + a 1 ^ 2 * b 3 - 2 * a 1 * a 3 * b 1 * b 3 + a 1 * b 3 ^ 2 + a
      1 * b 3 + a 3 ^ 2 * b 1 ^ 2 + a 3 ^ 2 * b 1 + a 3 * b 1 ^ 2 + a 3 * b 1

def y0_7 (a b : Fin 4 → ℝ) : ℝ := a 1 ^ 2 * b 2 ^ 2 + a 1 ^ 2 * b 2 - 2 * a 1 * a 2 * b 1 * b 2 + a 1 * b 2 ^ 2 + a
      1 * b 2 + a 2 ^ 2 * b 1 ^ 2 + a 2 ^ 2 * b 1 + a 2 * b 1 ^ 2 + a 2 * b 1

def y0_8 (a b : Fin 4 → ℝ) : ℝ := a 0 ^ 2 * b 3 ^ 2 + a 0 ^ 2 * b 3 - 2 * a 0 * a 3 * b 0 * b 3 + a 0 * b 3 ^ 2 + a
      0 * b 3 + a 3 ^ 2 * b 0 ^ 2 + a 3 ^ 2 * b 0 + a 3 * b 0 ^ 2 + a 3 * b 0

def y0_9 (a b : Fin 4 → ℝ) : ℝ := a 0 ^ 2 * b 2 ^ 2 + a 0 ^ 2 * b 2 - 2 * a 0 * a 2 * b 0 * b 2 + a 0 * b 2 ^ 2 + a
      0 * b 2 + a 2 ^ 2 * b 0 ^ 2 + a 2 ^ 2 * b 0 + a 2 * b 0 ^ 2 + a 2 * b 0

def y0_10 (a b : Fin 4 → ℝ) : ℝ := a 0 ^ 2 * b 1 ^ 2 + a 0 ^ 2 * b 1 - 2 * a 0 * a 1 * b 0 * b 1 + a 0 * b 1 ^ 2 +
      a 0 * b 1 + a 1 ^ 2 * b 0 ^ 2 + a 1 ^ 2 * b 0 + a 1 * b 0 ^ 2 + a 1 * b 0

def y1_0 (a b : Fin 4 → ℝ) : ℝ := a 0 ^ 2 * a 1 * b 2 ^ 2 + a 0 ^ 2 * a 1 * b 2 * b 3 + a 0 ^ 2 * a 1 * b 2 + a 0 ^
      2 * a 2 * b 1 ^ 2 + a 0 ^ 2 * a 2 * b 1 * b 3 + a 0 ^ 2 * a 2 * b 1 + a 0 ^ 2 * b 1 ^ 2 * b 2 + a 0 ^ 2 * b 1
      * b 2 ^ 2 + a 0 ^ 2 * b 1 * b 2 * b 3 + a 0 ^ 2 * b 1 * b 2 + a 0 * a 1 ^ 2 * b 2 ^ 2 + a 0 * a 1 ^ 2 * b 2 *
      b 3 + a 0 * a 1 ^ 2 * b 2 - 2 * a 0 * a 1 * a 2 * b 0 * b 1 - 2 * a 0 * a 1 * a 2 * b 0 * b 2 - a 0 * a 1 * a
      2 * b 0 * b 3 - 2 * a 0 * a 1 * a 2 * b 1 * b 2 - a 0 * a 1 * a 2 * b 1 * b 3 - a 0 * a 1 * a 2 * b 2 * b 3 -
      a 0 * a 1 * a 2 * b 3 ^ 2 - a 0 * a 1 * a 2 * b 3 + a 0 * a 1 * a 3 * b 2 ^ 2 + a 0 * a 1 * a 3 * b 2 * b 3 +
      a 0 * a 1 * a 3 * b 2 - 2 * a 0 * a 1 * b 0 * b 1 * b 2 + a 0 * a 1 * b 0 * b 2 + a 0 * a 1 * b 1 * b 2 + a 0
      * a 1 * b 2 ^ 2 + a 0 * a 1 * b 2 * b 3 + a 0 * a 1 * b 2 + a 0 * a 2 ^ 2 * b 1 ^ 2 + a 0 * a 2 ^ 2 * b 1 * b
      3 + a 0 * a 2 ^ 2 * b 1 + a 0 * a 2 * a 3 * b 1 ^ 2 + a 0 * a 2 * a 3 * b 1 * b 3 + a 0 * a 2 * a 3 * b 1 - 2
      * a 0 * a 2 * b 0 * b 1 * b 2 + a 0 * a 2 * b 0 * b 1 + a 0 * a 2 * b 1 ^ 2 + a 0 * a 2 * b 1 * b 2 + a 0 * a
      2 * b 1 * b 3 + a 0 * a 2 * b 1 - a 0 * a 3 * b 0 * b 1 * b 2 + a 0 * a 3 * b 1 ^ 2 * b 2 + a 0 * a 3 * b 1 *
      b 2 ^ 2 + a 0 * a 3 * b 1 * b 2 * b 3 + a 0 * a 3 * b 1 * b 2 + a 0 * b 1 ^ 2 * b 2 + a 0 * b 1 * b 2 ^ 2 + a
      0 * b 1 * b 2 * b 3 + a 0 * b 1 * b 2 + a 1 ^ 2 * a 2 * b 0 ^ 2 + a 1 ^ 2 * a 2 * b 0 * b 3 + a 1 ^ 2 * a 2 *
      b 0 + a 1 ^ 2 * b 0 ^ 2 * b 2 + a 1 ^ 2 * b 0 * b 2 ^ 2 + a 1 ^ 2 * b 0 * b 2 * b 3 + a 1 ^ 2 * b 0 * b 2 + a
      1 * a 2 ^ 2 * b 0 ^ 2 + a 1 * a 2 ^ 2 * b 0 * b 3 + a 1 * a 2 ^ 2 * b 0 + a 1 * a 2 * a 3 * b 0 ^ 2 + a 1 * a
      2 * a 3 * b 0 * b 3 + a 1 * a 2 * a 3 * b 0 + a 1 * a 2 * b 0 ^ 2 - 2 * a 1 * a 2 * b 0 * b 1 * b 2 + a 1 * a
      2 * b 0 * b 1 + a 1 * a 2 * b 0 * b 2 + a 1 * a 2 * b 0 * b 3 + a 1 * a 2 * b 0 + a 1 * a 3 * b 0 ^ 2 * b 2 -
      a 1 * a 3 * b 0 * b 1 * b 2 + a 1 * a 3 * b 0 * b 2 ^ 2 + a 1 * a 3 * b 0 * b 2 * b 3 + a 1 * a 3 * b 0 * b 2
      + a 1 * b 0 ^ 2 * b 2 + a 1 * b 0 * b 2 ^ 2 + a 1 * b 0 * b 2 * b 3 + a 1 * b 0 * b 2 + a 2 ^ 2 * b 0 ^ 2 * b
      1 + a 2 ^ 2 * b 0 * b 1 ^ 2 + a 2 ^ 2 * b 0 * b 1 * b 3 + a 2 ^ 2 * b 0 * b 1 + a 2 * a 3 * b 0 ^ 2 * b 1 + a
      2 * a 3 * b 0 * b 1 ^ 2 - a 2 * a 3 * b 0 * b 1 * b 2 + a 2 * a 3 * b 0 * b 1 * b 3 + a 2 * a 3 * b 0 * b 1 +
      a 2 * b 0 ^ 2 * b 1 + a 2 * b 0 * b 1 ^ 2 + a 2 * b 0 * b 1 * b 3 + a 2 * b 0 * b 1 - a 3 ^ 2 * b 0 * b 1 * b
      2 - a 3 * b 0 * b 1 * b 2

def y1_1 (a b : Fin 4 → ℝ) : ℝ := a 1 ^ 2 * b 2 ^ 2 + a 1 ^ 2 * b 2 * b 3 + a 1 ^ 2 * b 2 - 2 * a 1 * a 2 * b 1 * b
      2 + a 1 * a 3 * b 2 ^ 2 + a 1 * a 3 * b 2 * b 3 + a 1 * a 3 * b 2 + a 1 * b 2 ^ 2 + a 1 * b 2 * b 3 + a 1 * b
      2 + a 2 ^ 2 * b 1 ^ 2 + a 2 ^ 2 * b 1 * b 3 + a 2 ^ 2 * b 1 + a 2 * a 3 * b 1 ^ 2 + a 2 * a 3 * b 1 * b 3 + a
      2 * a 3 * b 1 + a 2 * b 1 ^ 2 + a 2 * b 1 * b 3 + a 2 * b 1

def y1_2 (a b : Fin 4 → ℝ) : ℝ := a 0 ^ 2 * b 2 ^ 2 + a 0 ^ 2 * b 2 * b 3 + a 0 ^ 2 * b 2 - 2 * a 0 * a 2 * b 0 * b
      2 + a 0 * a 3 * b 2 ^ 2 + a 0 * a 3 * b 2 * b 3 + a 0 * a 3 * b 2 + a 0 * b 2 ^ 2 + a 0 * b 2 * b 3 + a 0 * b
      2 + a 2 ^ 2 * b 0 ^ 2 + a 2 ^ 2 * b 0 * b 3 + a 2 ^ 2 * b 0 + a 2 * a 3 * b 0 ^ 2 + a 2 * a 3 * b 0 * b 3 + a
      2 * a 3 * b 0 + a 2 * b 0 ^ 2 + a 2 * b 0 * b 3 + a 2 * b 0

def y1_3 (a b : Fin 4 → ℝ) : ℝ := a 0 ^ 2 * b 1 ^ 2 + a 0 ^ 2 * b 1 * b 3 + a 0 ^ 2 * b 1 - 2 * a 0 * a 1 * b 0 * b
      1 + a 0 * a 3 * b 1 ^ 2 + a 0 * a 3 * b 1 * b 3 + a 0 * a 3 * b 1 + a 0 * b 1 ^ 2 + a 0 * b 1 * b 3 + a 0 * b
      1 + a 1 ^ 2 * b 0 ^ 2 + a 1 ^ 2 * b 0 * b 3 + a 1 ^ 2 * b 0 + a 1 * a 3 * b 0 ^ 2 + a 1 * a 3 * b 0 * b 3 + a
      1 * a 3 * b 0 + a 1 * b 0 ^ 2 + a 1 * b 0 * b 3 + a 1 * b 0

def y1_4 (a b : Fin 4 → ℝ) : ℝ := a 0 * a 1 * b 0 * b 2 + a 0 * a 1 * b 1 * b 2 + a 0 * a 2 * b 0 * b 1 + a 0 * a 2
      * b 1 * b 2 + a 1 * a 2 * b 0 * b 1 + a 1 * a 2 * b 0 * b 2

def y2_0 (a b : Fin 4 → ℝ) : ℝ := a 0 ^ 2 * a 1 * b 2 * b 3 + a 0 ^ 2 * a 1 * b 3 ^ 2 + a 0 ^ 2 * a 1 * b 3 + a 0 ^
      2 * a 3 * b 1 ^ 2 + a 0 ^ 2 * a 3 * b 1 * b 2 + a 0 ^ 2 * a 3 * b 1 + a 0 ^ 2 * b 1 ^ 2 * b 3 + a 0 ^ 2 * b 1
      * b 2 * b 3 + a 0 ^ 2 * b 1 * b 3 ^ 2 + a 0 ^ 2 * b 1 * b 3 + a 0 * a 1 ^ 2 * b 2 * b 3 + a 0 * a 1 ^ 2 * b 3
      ^ 2 + a 0 * a 1 ^ 2 * b 3 + a 0 * a 1 * a 2 * b 2 * b 3 + a 0 * a 1 * a 2 * b 3 ^ 2 + a 0 * a 1 * a 2 * b 3 -
      2 * a 0 * a 1 * a 3 * b 0 * b 1 - a 0 * a 1 * a 3 * b 0 * b 2 - 2 * a 0 * a 1 * a 3 * b 0 * b 3 - a 0 * a 1 *
      a 3 * b 1 * b 2 - 2 * a 0 * a 1 * a 3 * b 1 * b 3 - a 0 * a 1 * a 3 * b 2 ^ 2 - a 0 * a 1 * a 3 * b 2 * b 3 -
      a 0 * a 1 * a 3 * b 2 - 2 * a 0 * a 1 * b 0 * b 1 * b 3 + a 0 * a 1 * b 0 * b 3 + a 0 * a 1 * b 1 * b 3 + a 0
      * a 1 * b 2 * b 3 + a 0 * a 1 * b 3 ^ 2 + a 0 * a 1 * b 3 + a 0 * a 2 * a 3 * b 1 ^ 2 + a 0 * a 2 * a 3 * b 1
      * b 2 + a 0 * a 2 * a 3 * b 1 - a 0 * a 2 * b 0 * b 1 * b 3 + a 0 * a 2 * b 1 ^ 2 * b 3 + a 0 * a 2 * b 1 * b
      2 * b 3 + a 0 * a 2 * b 1 * b 3 ^ 2 + a 0 * a 2 * b 1 * b 3 + a 0 * a 3 ^ 2 * b 1 ^ 2 + a 0 * a 3 ^ 2 * b 1 *
      b 2 + a 0 * a 3 ^ 2 * b 1 - 2 * a 0 * a 3 * b 0 * b 1 * b 3 + a 0 * a 3 * b 0 * b 1 + a 0 * a 3 * b 1 ^ 2 + a
      0 * a 3 * b 1 * b 2 + a 0 * a 3 * b 1 * b 3 + a 0 * a 3 * b 1 + a 0 * b 1 ^ 2 * b 3 + a 0 * b 1 * b 2 * b 3 +
      a 0 * b 1 * b 3 ^ 2 + a 0 * b 1 * b 3 + a 1 ^ 2 * a 3 * b 0 ^ 2 + a 1 ^ 2 * a 3 * b 0 * b 2 + a 1 ^ 2 * a 3 *
      b 0 + a 1 ^ 2 * b 0 ^ 2 * b 3 + a 1 ^ 2 * b 0 * b 2 * b 3 + a 1 ^ 2 * b 0 * b 3 ^ 2 + a 1 ^ 2 * b 0 * b 3 + a
      1 * a 2 * a 3 * b 0 ^ 2 + a 1 * a 2 * a 3 * b 0 * b 2 + a 1 * a 2 * a 3 * b 0 + a 1 * a 2 * b 0 ^ 2 * b 3 - a
      1 * a 2 * b 0 * b 1 * b 3 + a 1 * a 2 * b 0 * b 2 * b 3 + a 1 * a 2 * b 0 * b 3 ^ 2 + a 1 * a 2 * b 0 * b 3 +
      a 1 * a 3 ^ 2 * b 0 ^ 2 + a 1 * a 3 ^ 2 * b 0 * b 2 + a 1 * a 3 ^ 2 * b 0 + a 1 * a 3 * b 0 ^ 2 - 2 * a 1 * a
      3 * b 0 * b 1 * b 3 + a 1 * a 3 * b 0 * b 1 + a 1 * a 3 * b 0 * b 2 + a 1 * a 3 * b 0 * b 3 + a 1 * a 3 * b 0
      + a 1 * b 0 ^ 2 * b 3 + a 1 * b 0 * b 2 * b 3 + a 1 * b 0 * b 3 ^ 2 + a 1 * b 0 * b 3 - a 2 ^ 2 * b 0 * b 1 *
      b 3 + a 2 * a 3 * b 0 ^ 2 * b 1 + a 2 * a 3 * b 0 * b 1 ^ 2 + a 2 * a 3 * b 0 * b 1 * b 2 - a 2 * a 3 * b 0 *
      b 1 * b 3 + a 2 * a 3 * b 0 * b 1 - a 2 * b 0 * b 1 * b 3 + a 3 ^ 2 * b 0 ^ 2 * b 1 + a 3 ^ 2 * b 0 * b 1 ^ 2
      + a 3 ^ 2 * b 0 * b 1 * b 2 + a 3 ^ 2 * b 0 * b 1 + a 3 * b 0 ^ 2 * b 1 + a 3 * b 0 * b 1 ^ 2 + a 3 * b 0 * b
      1 * b 2 + a 3 * b 0 * b 1

def y2_1 (a b : Fin 4 → ℝ) : ℝ := a 1 ^ 2 * b 2 * b 3 + a 1 ^ 2 * b 3 ^ 2 + a 1 ^ 2 * b 3 + a 1 * a 2 * b 2 * b 3 +
      a 1 * a 2 * b 3 ^ 2 + a 1 * a 2 * b 3 - 2 * a 1 * a 3 * b 1 * b 3 + a 1 * b 2 * b 3 + a 1 * b 3 ^ 2 + a 1 * b
      3 + a 2 * a 3 * b 1 ^ 2 + a 2 * a 3 * b 1 * b 2 + a 2 * a 3 * b 1 + a 3 ^ 2 * b 1 ^ 2 + a 3 ^ 2 * b 1 * b 2 +
      a 3 ^ 2 * b 1 + a 3 * b 1 ^ 2 + a 3 * b 1 * b 2 + a 3 * b 1

def y2_2 (a b : Fin 4 → ℝ) : ℝ := a 0 ^ 2 * b 2 * b 3 + a 0 ^ 2 * b 3 ^ 2 + a 0 ^ 2 * b 3 + a 0 * a 2 * b 2 * b 3 +
      a 0 * a 2 * b 3 ^ 2 + a 0 * a 2 * b 3 - 2 * a 0 * a 3 * b 0 * b 3 + a 0 * b 2 * b 3 + a 0 * b 3 ^ 2 + a 0 * b
      3 + a 2 * a 3 * b 0 ^ 2 + a 2 * a 3 * b 0 * b 2 + a 2 * a 3 * b 0 + a 3 ^ 2 * b 0 ^ 2 + a 3 ^ 2 * b 0 * b 2 +
      a 3 ^ 2 * b 0 + a 3 * b 0 ^ 2 + a 3 * b 0 * b 2 + a 3 * b 0

def y2_3 (a b : Fin 4 → ℝ) : ℝ := a 0 * a 1 * b 0 * b 3 + a 0 * a 1 * b 1 * b 3 + a 0 * a 3 * b 0 * b 1 + a 0 * a 3
      * b 1 * b 3 + a 1 * a 3 * b 0 * b 1 + a 1 * a 3 * b 0 * b 3

def y2_4 (a b : Fin 4 → ℝ) : ℝ := a 0 ^ 2 * b 1 ^ 2 + a 0 ^ 2 * b 1 * b 2 + a 0 ^ 2 * b 1 - 2 * a 0 * a 1 * b 0 * b
      1 + a 0 * a 2 * b 1 ^ 2 + a 0 * a 2 * b 1 * b 2 + a 0 * a 2 * b 1 + a 0 * b 1 ^ 2 + a 0 * b 1 * b 2 + a 0 * b
      1 + a 1 ^ 2 * b 0 ^ 2 + a 1 ^ 2 * b 0 * b 2 + a 1 ^ 2 * b 0 + a 1 * a 2 * b 0 ^ 2 + a 1 * a 2 * b 0 * b 2 + a
      1 * a 2 * b 0 + a 1 * b 0 ^ 2 + a 1 * b 0 * b 2 + a 1 * b 0

def y3_0 (a b : Fin 4 → ℝ) : ℝ := - a 0 ^ 2 * a 1 * b 2 * b 3 - a 0 * a 1 ^ 2 * b 2 * b 3 - a 0 * a 1 * a 2 * b 2 *
      b 3 - a 0 * a 1 * a 3 * b 2 * b 3 - a 0 * a 1 * b 0 * b 2 * b 3 - a 0 * a 1 * b 1 * b 2 * b 3 - a 0 * a 1 * b
      2 ^ 2 * b 3 - a 0 * a 1 * b 2 * b 3 ^ 2 - a 0 * a 1 * b 2 * b 3 - a 0 * a 2 * a 3 * b 0 * b 1 - a 1 * a 2 * a
      3 * b 0 * b 1 - a 2 ^ 2 * a 3 * b 0 * b 1 - a 2 * a 3 ^ 2 * b 0 * b 1 - a 2 * a 3 * b 0 ^ 2 * b 1 - a 2 * a 3
      * b 0 * b 1 ^ 2 - a 2 * a 3 * b 0 * b 1 * b 2 - a 2 * a 3 * b 0 * b 1 * b 3 - a 2 * a 3 * b 0 * b 1

def y3_1 (a b : Fin 4 → ℝ) : ℝ := - a 1 ^ 2 * b 2 * b 3 - a 1 * a 2 * b 2 * b 3 - a 1 * a 3 * b 2 * b 3 - a 1 * b 2
      * b 3 - a 2 * a 3 * b 1 ^ 2 - a 2 * a 3 * b 1 * b 2 - a 2 * a 3 * b 1 * b 3 - a 2 * a 3 * b 1

def y3_2 (a b : Fin 4 → ℝ) : ℝ := - a 0 ^ 2 * b 2 * b 3 - a 0 * a 2 * b 2 * b 3 - a 0 * a 3 * b 2 * b 3 - a 0 * b 2
      * b 3 - a 2 * a 3 * b 0 ^ 2 - a 2 * a 3 * b 0 * b 2 - a 2 * a 3 * b 0 * b 3 - a 2 * a 3 * b 0

def y3_3 (a b : Fin 4 → ℝ) : ℝ := - a 0 * a 1 * b 0 * b 3 - a 0 * a 1 * b 1 * b 3 - a 0 * a 1 * b 3 ^ 2 - a 0 * a 1
      * b 3 - a 0 * a 3 * b 0 * b 1 - a 1 * a 3 * b 0 * b 1 - a 3 ^ 2 * b 0 * b 1 - a 3 * b 0 * b 1

def y3_4 (a b : Fin 4 → ℝ) : ℝ := - a 0 * a 1 * b 0 * b 2 - a 0 * a 1 * b 1 * b 2 - a 0 * a 1 * b 2 ^ 2 - a 0 * a 1
      * b 2 - a 0 * a 2 * b 0 * b 1 - a 1 * a 2 * b 0 * b 1 - a 2 ^ 2 * b 0 * b 1 - a 2 * b 0 * b 1

def y4_0 (a b : Fin 4 → ℝ) : ℝ := a 0 ^ 2 * b 1 ^ 2 + a 0 ^ 2 * b 1 * b 2 + a 0 ^ 2 * b 1 * b 3 + a 0 ^ 2 * b 1 - 2
      * a 0 * a 1 * b 0 * b 1 - a 0 * a 1 * b 0 * b 2 - a 0 * a 1 * b 0 * b 3 - a 0 * a 1 * b 1 * b 2 - a 0 * a 1 *
      b 1 * b 3 - a 0 * a 1 * b 2 ^ 2 - 2 * a 0 * a 1 * b 2 * b 3 - a 0 * a 1 * b 2 - a 0 * a 1 * b 3 ^ 2 - a 0 * a
      1 * b 3 - a 0 * a 2 * b 0 * b 1 + a 0 * a 2 * b 1 ^ 2 + a 0 * a 2 * b 1 * b 2 + a 0 * a 2 * b 1 * b 3 + a 0 *
      a 2 * b 1 - a 0 * a 3 * b 0 * b 1 + a 0 * a 3 * b 1 ^ 2 + a 0 * a 3 * b 1 * b 2 + a 0 * a 3 * b 1 * b 3 + a 0
      * a 3 * b 1 + a 0 * b 1 ^ 2 + a 0 * b 1 * b 2 + a 0 * b 1 * b 3 + a 0 * b 1 + a 1 ^ 2 * b 0 ^ 2 + a 1 ^ 2 * b
      0 * b 2 + a 1 ^ 2 * b 0 * b 3 + a 1 ^ 2 * b 0 + a 1 * a 2 * b 0 ^ 2 - a 1 * a 2 * b 0 * b 1 + a 1 * a 2 * b 0
      * b 2 + a 1 * a 2 * b 0 * b 3 + a 1 * a 2 * b 0 + a 1 * a 3 * b 0 ^ 2 - a 1 * a 3 * b 0 * b 1 + a 1 * a 3 * b
      0 * b 2 + a 1 * a 3 * b 0 * b 3 + a 1 * a 3 * b 0 + a 1 * b 0 ^ 2 + a 1 * b 0 * b 2 + a 1 * b 0 * b 3 + a 1 *
      b 0 - a 2 ^ 2 * b 0 * b 1 - 2 * a 2 * a 3 * b 0 * b 1 - a 2 * b 0 * b 1 - a 3 ^ 2 * b 0 * b 1 - a 3 * b 0 * b
      1

def y5_0 (a b : Fin 4 → ℝ) : ℝ := a 0 ^ 2 * a 2 * b 1 * b 3 + a 0 ^ 2 * a 2 * b 3 ^ 2 + a 0 ^ 2 * a 2 * b 3 + a 0 ^
      2 * a 3 * b 1 * b 2 + a 0 ^ 2 * a 3 * b 2 ^ 2 + a 0 ^ 2 * a 3 * b 2 + a 0 ^ 2 * b 1 * b 2 * b 3 + a 0 ^ 2 * b
      2 ^ 2 * b 3 + a 0 ^ 2 * b 2 * b 3 ^ 2 + a 0 ^ 2 * b 2 * b 3 + a 0 * a 1 * a 2 * b 1 * b 3 + a 0 * a 1 * a 2 *
      b 3 ^ 2 + a 0 * a 1 * a 2 * b 3 + a 0 * a 1 * a 3 * b 1 * b 2 + a 0 * a 1 * a 3 * b 2 ^ 2 + a 0 * a 1 * a 3 *
      b 2 - a 0 * a 1 * b 0 * b 2 * b 3 + a 0 * a 1 * b 1 * b 2 * b 3 + a 0 * a 1 * b 2 ^ 2 * b 3 + a 0 * a 1 * b 2
      * b 3 ^ 2 + a 0 * a 1 * b 2 * b 3 + a 0 * a 2 ^ 2 * b 1 * b 3 + a 0 * a 2 ^ 2 * b 3 ^ 2 + a 0 * a 2 ^ 2 * b 3
      - a 0 * a 2 * a 3 * b 0 * b 1 - 2 * a 0 * a 2 * a 3 * b 0 * b 2 - 2 * a 0 * a 2 * a 3 * b 0 * b 3 - a 0 * a 2
      * a 3 * b 1 ^ 2 - a 0 * a 2 * a 3 * b 1 * b 2 - a 0 * a 2 * a 3 * b 1 * b 3 - a 0 * a 2 * a 3 * b 1 - 2 * a 0
      * a 2 * a 3 * b 2 * b 3 - 2 * a 0 * a 2 * b 0 * b 2 * b 3 + a 0 * a 2 * b 0 * b 3 + a 0 * a 2 * b 1 * b 3 + a
      0 * a 2 * b 2 * b 3 + a 0 * a 2 * b 3 ^ 2 + a 0 * a 2 * b 3 + a 0 * a 3 ^ 2 * b 1 * b 2 + a 0 * a 3 ^ 2 * b 2
      ^ 2 + a 0 * a 3 ^ 2 * b 2 - 2 * a 0 * a 3 * b 0 * b 2 * b 3 + a 0 * a 3 * b 0 * b 2 + a 0 * a 3 * b 1 * b 2 +
      a 0 * a 3 * b 2 ^ 2 + a 0 * a 3 * b 2 * b 3 + a 0 * a 3 * b 2 + a 0 * b 1 * b 2 * b 3 + a 0 * b 2 ^ 2 * b 3 +
      a 0 * b 2 * b 3 ^ 2 + a 0 * b 2 * b 3 - a 1 ^ 2 * b 0 * b 2 * b 3 + a 1 * a 2 * a 3 * b 0 ^ 2 + a 1 * a 2 * a
      3 * b 0 * b 1 + a 1 * a 2 * a 3 * b 0 + a 1 * a 2 * b 0 ^ 2 * b 3 + a 1 * a 2 * b 0 * b 1 * b 3 - a 1 * a 2 *
      b 0 * b 2 * b 3 + a 1 * a 2 * b 0 * b 3 ^ 2 + a 1 * a 2 * b 0 * b 3 + a 1 * a 3 * b 0 ^ 2 * b 2 + a 1 * a 3 *
      b 0 * b 1 * b 2 + a 1 * a 3 * b 0 * b 2 ^ 2 - a 1 * a 3 * b 0 * b 2 * b 3 + a 1 * a 3 * b 0 * b 2 - a 1 * b 0
      * b 2 * b 3 + a 2 ^ 2 * a 3 * b 0 ^ 2 + a 2 ^ 2 * a 3 * b 0 * b 1 + a 2 ^ 2 * a 3 * b 0 + a 2 ^ 2 * b 0 ^ 2 *
      b 3 + a 2 ^ 2 * b 0 * b 1 * b 3 + a 2 ^ 2 * b 0 * b 3 ^ 2 + a 2 ^ 2 * b 0 * b 3 + a 2 * a 3 ^ 2 * b 0 ^ 2 + a
      2 * a 3 ^ 2 * b 0 * b 1 + a 2 * a 3 ^ 2 * b 0 + a 2 * a 3 * b 0 ^ 2 + a 2 * a 3 * b 0 * b 1 - 2 * a 2 * a 3 *
      b 0 * b 2 * b 3 + a 2 * a 3 * b 0 * b 2 + a 2 * a 3 * b 0 * b 3 + a 2 * a 3 * b 0 + a 2 * b 0 ^ 2 * b 3 + a 2
      * b 0 * b 1 * b 3 + a 2 * b 0 * b 3 ^ 2 + a 2 * b 0 * b 3 + a 3 ^ 2 * b 0 ^ 2 * b 2 + a 3 ^ 2 * b 0 * b 1 * b
      2 + a 3 ^ 2 * b 0 * b 2 ^ 2 + a 3 ^ 2 * b 0 * b 2 + a 3 * b 0 ^ 2 * b 2 + a 3 * b 0 * b 1 * b 2 + a 3 * b 0 *
      b 2 ^ 2 + a 3 * b 0 * b 2

def y5_1 (a b : Fin 4 → ℝ) : ℝ := a 1 * a 2 * b 1 * b 3 + a 1 * a 2 * b 3 ^ 2 + a 1 * a 2 * b 3 + a 1 * a 3 * b 1 *
      b 2 + a 1 * a 3 * b 2 ^ 2 + a 1 * a 3 * b 2 + a 2 ^ 2 * b 1 * b 3 + a 2 ^ 2 * b 3 ^ 2 + a 2 ^ 2 * b 3 - 2 * a
      2 * a 3 * b 2 * b 3 + a 2 * b 1 * b 3 + a 2 * b 3 ^ 2 + a 2 * b 3 + a 3 ^ 2 * b 1 * b 2 + a 3 ^ 2 * b 2 ^ 2 +
      a 3 ^ 2 * b 2 + a 3 * b 1 * b 2 + a 3 * b 2 ^ 2 + a 3 * b 2

def y5_2 (a b : Fin 4 → ℝ) : ℝ := a 0 * a 2 * b 0 * b 3 + a 0 * a 2 * b 2 * b 3 + a 0 * a 3 * b 0 * b 2 + a 0 * a 3
      * b 2 * b 3 + a 2 * a 3 * b 0 * b 2 + a 2 * a 3 * b 0 * b 3

def y5_3 (a b : Fin 4 → ℝ) : ℝ := a 0 ^ 2 * b 1 * b 3 + a 0 ^ 2 * b 3 ^ 2 + a 0 ^ 2 * b 3 + a 0 * a 1 * b 1 * b 3 +
      a 0 * a 1 * b 3 ^ 2 + a 0 * a 1 * b 3 - 2 * a 0 * a 3 * b 0 * b 3 + a 0 * b 1 * b 3 + a 0 * b 3 ^ 2 + a 0 * b
      3 + a 1 * a 3 * b 0 ^ 2 + a 1 * a 3 * b 0 * b 1 + a 1 * a 3 * b 0 + a 3 ^ 2 * b 0 ^ 2 + a 3 ^ 2 * b 0 * b 1 +
      a 3 ^ 2 * b 0 + a 3 * b 0 ^ 2 + a 3 * b 0 * b 1 + a 3 * b 0

def y5_4 (a b : Fin 4 → ℝ) : ℝ := a 0 ^ 2 * b 1 * b 2 + a 0 ^ 2 * b 2 ^ 2 + a 0 ^ 2 * b 2 + a 0 * a 1 * b 1 * b 2 +
      a 0 * a 1 * b 2 ^ 2 + a 0 * a 1 * b 2 - 2 * a 0 * a 2 * b 0 * b 2 + a 0 * b 1 * b 2 + a 0 * b 2 ^ 2 + a 0 * b
      2 + a 1 * a 2 * b 0 ^ 2 + a 1 * a 2 * b 0 * b 1 + a 1 * a 2 * b 0 + a 2 ^ 2 * b 0 ^ 2 + a 2 ^ 2 * b 0 * b 1 +
      a 2 ^ 2 * b 0 + a 2 * b 0 ^ 2 + a 2 * b 0 * b 1 + a 2 * b 0

def y6_0 (a b : Fin 4 → ℝ) : ℝ := - a 0 ^ 2 * a 2 * b 1 * b 3 - a 0 * a 1 * a 2 * b 1 * b 3 - a 0 * a 1 * a 3 * b 0
      * b 2 - a 0 * a 2 ^ 2 * b 1 * b 3 - a 0 * a 2 * a 3 * b 1 * b 3 - a 0 * a 2 * b 0 * b 1 * b 3 - a 0 * a 2 * b
      1 ^ 2 * b 3 - a 0 * a 2 * b 1 * b 2 * b 3 - a 0 * a 2 * b 1 * b 3 ^ 2 - a 0 * a 2 * b 1 * b 3 - a 1 ^ 2 * a 3
      * b 0 * b 2 - a 1 * a 2 * a 3 * b 0 * b 2 - a 1 * a 3 ^ 2 * b 0 * b 2 - a 1 * a 3 * b 0 ^ 2 * b 2 - a 1 * a 3
      * b 0 * b 1 * b 2 - a 1 * a 3 * b 0 * b 2 ^ 2 - a 1 * a 3 * b 0 * b 2 * b 3 - a 1 * a 3 * b 0 * b 2

def y6_1 (a b : Fin 4 → ℝ) : ℝ := - a 1 * a 2 * b 1 * b 3 - a 1 * a 3 * b 1 * b 2 - a 1 * a 3 * b 2 ^ 2 - a 1 * a 3
      * b 2 * b 3 - a 1 * a 3 * b 2 - a 2 ^ 2 * b 1 * b 3 - a 2 * a 3 * b 1 * b 3 - a 2 * b 1 * b 3

def y6_2 (a b : Fin 4 → ℝ) : ℝ := - a 0 * a 2 * b 0 * b 3 - a 0 * a 2 * b 2 * b 3 - a 0 * a 2 * b 3 ^ 2 - a 0 * a 2
      * b 3 - a 0 * a 3 * b 0 * b 2 - a 2 * a 3 * b 0 * b 2 - a 3 ^ 2 * b 0 * b 2 - a 3 * b 0 * b 2

def y6_3 (a b : Fin 4 → ℝ) : ℝ := - a 0 ^ 2 * b 1 * b 3 - a 0 * a 1 * b 1 * b 3 - a 0 * a 3 * b 1 * b 3 - a 0 * b 1
      * b 3 - a 1 * a 3 * b 0 ^ 2 - a 1 * a 3 * b 0 * b 1 - a 1 * a 3 * b 0 * b 3 - a 1 * a 3 * b 0

def y6_4 (a b : Fin 4 → ℝ) : ℝ := - a 0 * a 1 * b 0 * b 2 - a 0 * a 2 * b 0 * b 1 - a 0 * a 2 * b 1 ^ 2 - a 0 * a 2
      * b 1 * b 2 - a 0 * a 2 * b 1 - a 1 ^ 2 * b 0 * b 2 - a 1 * a 2 * b 0 * b 2 - a 1 * b 0 * b 2

def y7_0 (a b : Fin 4 → ℝ) : ℝ := a 0 ^ 2 * b 1 * b 2 + a 0 ^ 2 * b 2 ^ 2 + a 0 ^ 2 * b 2 * b 3 + a 0 ^ 2 * b 2 - a
      0 * a 1 * b 0 * b 2 + a 0 * a 1 * b 1 * b 2 + a 0 * a 1 * b 2 ^ 2 + a 0 * a 1 * b 2 * b 3 + a 0 * a 1 * b 2 -
      a 0 * a 2 * b 0 * b 1 - 2 * a 0 * a 2 * b 0 * b 2 - a 0 * a 2 * b 0 * b 3 - a 0 * a 2 * b 1 ^ 2 - a 0 * a 2 *
      b 1 * b 2 - 2 * a 0 * a 2 * b 1 * b 3 - a 0 * a 2 * b 1 - a 0 * a 2 * b 2 * b 3 - a 0 * a 2 * b 3 ^ 2 - a 0 *
      a 2 * b 3 - a 0 * a 3 * b 0 * b 2 + a 0 * a 3 * b 1 * b 2 + a 0 * a 3 * b 2 ^ 2 + a 0 * a 3 * b 2 * b 3 + a 0
      * a 3 * b 2 + a 0 * b 1 * b 2 + a 0 * b 2 ^ 2 + a 0 * b 2 * b 3 + a 0 * b 2 - a 1 ^ 2 * b 0 * b 2 + a 1 * a 2
      * b 0 ^ 2 + a 1 * a 2 * b 0 * b 1 - a 1 * a 2 * b 0 * b 2 + a 1 * a 2 * b 0 * b 3 + a 1 * a 2 * b 0 - 2 * a 1
      * a 3 * b 0 * b 2 - a 1 * b 0 * b 2 + a 2 ^ 2 * b 0 ^ 2 + a 2 ^ 2 * b 0 * b 1 + a 2 ^ 2 * b 0 * b 3 + a 2 ^ 2
      * b 0 + a 2 * a 3 * b 0 ^ 2 + a 2 * a 3 * b 0 * b 1 - a 2 * a 3 * b 0 * b 2 + a 2 * a 3 * b 0 * b 3 + a 2 * a
      3 * b 0 + a 2 * b 0 ^ 2 + a 2 * b 0 * b 1 + a 2 * b 0 * b 3 + a 2 * b 0 - a 3 ^ 2 * b 0 * b 2 - a 3 * b 0 * b
      2

def y8_0 (a b : Fin 4 → ℝ) : ℝ := - a 0 ^ 2 * a 3 * b 1 * b 2 - a 0 * a 1 * a 2 * b 0 * b 3 - a 0 * a 1 * a 3 * b 1
      * b 2 - a 0 * a 2 * a 3 * b 1 * b 2 - a 0 * a 3 ^ 2 * b 1 * b 2 - a 0 * a 3 * b 0 * b 1 * b 2 - a 0 * a 3 * b
      1 ^ 2 * b 2 - a 0 * a 3 * b 1 * b 2 ^ 2 - a 0 * a 3 * b 1 * b 2 * b 3 - a 0 * a 3 * b 1 * b 2 - a 1 ^ 2 * a 2
      * b 0 * b 3 - a 1 * a 2 ^ 2 * b 0 * b 3 - a 1 * a 2 * a 3 * b 0 * b 3 - a 1 * a 2 * b 0 ^ 2 * b 3 - a 1 * a 2
      * b 0 * b 1 * b 3 - a 1 * a 2 * b 0 * b 2 * b 3 - a 1 * a 2 * b 0 * b 3 ^ 2 - a 1 * a 2 * b 0 * b 3

def y8_1 (a b : Fin 4 → ℝ) : ℝ := - a 1 * a 2 * b 1 * b 3 - a 1 * a 2 * b 2 * b 3 - a 1 * a 2 * b 3 ^ 2 - a 1 * a 2
      * b 3 - a 1 * a 3 * b 1 * b 2 - a 2 * a 3 * b 1 * b 2 - a 3 ^ 2 * b 1 * b 2 - a 3 * b 1 * b 2

def y8_2 (a b : Fin 4 → ℝ) : ℝ := - a 0 * a 2 * b 0 * b 3 - a 0 * a 3 * b 0 * b 2 - a 0 * a 3 * b 2 ^ 2 - a 0 * a 3
      * b 2 * b 3 - a 0 * a 3 * b 2 - a 2 ^ 2 * b 0 * b 3 - a 2 * a 3 * b 0 * b 3 - a 2 * b 0 * b 3

def y8_3 (a b : Fin 4 → ℝ) : ℝ := - a 0 * a 1 * b 0 * b 3 - a 0 * a 3 * b 0 * b 1 - a 0 * a 3 * b 1 ^ 2 - a 0 * a 3
      * b 1 * b 3 - a 0 * a 3 * b 1 - a 1 ^ 2 * b 0 * b 3 - a 1 * a 3 * b 0 * b 3 - a 1 * b 0 * b 3

def y8_4 (a b : Fin 4 → ℝ) : ℝ := - a 0 ^ 2 * b 1 * b 2 - a 0 * a 1 * b 1 * b 2 - a 0 * a 2 * b 1 * b 2 - a 0 * b 1
      * b 2 - a 1 * a 2 * b 0 ^ 2 - a 1 * a 2 * b 0 * b 1 - a 1 * a 2 * b 0 * b 2 - a 1 * a 2 * b 0

def y9_0 (a b : Fin 4 → ℝ) : ℝ := - a 0 ^ 2 * b 1 * b 2 * b 3 + a 0 * a 1 * a 2 * b 0 * b 3 + a 0 * a 1 * a 2 * b 3
      ^ 2 + a 0 * a 1 * a 2 * b 3 + a 0 * a 1 * a 3 * b 0 * b 2 + a 0 * a 1 * a 3 * b 2 ^ 2 + a 0 * a 1 * a 3 * b 2
      + a 0 * a 1 * b 0 * b 2 * b 3 - a 0 * a 1 * b 1 * b 2 * b 3 + a 0 * a 1 * b 2 ^ 2 * b 3 + a 0 * a 1 * b 2 * b
      3 ^ 2 + a 0 * a 1 * b 2 * b 3 + a 0 * a 2 * a 3 * b 0 * b 1 + a 0 * a 2 * a 3 * b 1 ^ 2 + a 0 * a 2 * a 3 * b
      1 + a 0 * a 2 * b 0 * b 1 * b 3 + a 0 * a 2 * b 1 ^ 2 * b 3 - a 0 * a 2 * b 1 * b 2 * b 3 + a 0 * a 2 * b 1 *
      b 3 ^ 2 + a 0 * a 2 * b 1 * b 3 + a 0 * a 3 * b 0 * b 1 * b 2 + a 0 * a 3 * b 1 ^ 2 * b 2 + a 0 * a 3 * b 1 *
      b 2 ^ 2 - a 0 * a 3 * b 1 * b 2 * b 3 + a 0 * a 3 * b 1 * b 2 - a 0 * b 1 * b 2 * b 3 + a 1 ^ 2 * a 2 * b 0 *
      b 3 + a 1 ^ 2 * a 2 * b 3 ^ 2 + a 1 ^ 2 * a 2 * b 3 + a 1 ^ 2 * a 3 * b 0 * b 2 + a 1 ^ 2 * a 3 * b 2 ^ 2 + a
      1 ^ 2 * a 3 * b 2 + a 1 ^ 2 * b 0 * b 2 * b 3 + a 1 ^ 2 * b 2 ^ 2 * b 3 + a 1 ^ 2 * b 2 * b 3 ^ 2 + a 1 ^ 2 *
      b 2 * b 3 + a 1 * a 2 ^ 2 * b 0 * b 3 + a 1 * a 2 ^ 2 * b 3 ^ 2 + a 1 * a 2 ^ 2 * b 3 - a 1 * a 2 * a 3 * b 0
      ^ 2 - a 1 * a 2 * a 3 * b 0 * b 1 - a 1 * a 2 * a 3 * b 0 * b 2 - a 1 * a 2 * a 3 * b 0 * b 3 - a 1 * a 2 * a
      3 * b 0 - 2 * a 1 * a 2 * a 3 * b 1 * b 2 - 2 * a 1 * a 2 * a 3 * b 1 * b 3 - 2 * a 1 * a 2 * a 3 * b 2 * b 3
      + a 1 * a 2 * b 0 * b 3 - 2 * a 1 * a 2 * b 1 * b 2 * b 3 + a 1 * a 2 * b 1 * b 3 + a 1 * a 2 * b 2 * b 3 + a
      1 * a 2 * b 3 ^ 2 + a 1 * a 2 * b 3 + a 1 * a 3 ^ 2 * b 0 * b 2 + a 1 * a 3 ^ 2 * b 2 ^ 2 + a 1 * a 3 ^ 2 * b
      2 + a 1 * a 3 * b 0 * b 2 - 2 * a 1 * a 3 * b 1 * b 2 * b 3 + a 1 * a 3 * b 1 * b 2 + a 1 * a 3 * b 2 ^ 2 + a
      1 * a 3 * b 2 * b 3 + a 1 * a 3 * b 2 + a 1 * b 0 * b 2 * b 3 + a 1 * b 2 ^ 2 * b 3 + a 1 * b 2 * b 3 ^ 2 + a
      1 * b 2 * b 3 + a 2 ^ 2 * a 3 * b 0 * b 1 + a 2 ^ 2 * a 3 * b 1 ^ 2 + a 2 ^ 2 * a 3 * b 1 + a 2 ^ 2 * b 0 * b
      1 * b 3 + a 2 ^ 2 * b 1 ^ 2 * b 3 + a 2 ^ 2 * b 1 * b 3 ^ 2 + a 2 ^ 2 * b 1 * b 3 + a 2 * a 3 ^ 2 * b 0 * b 1
      + a 2 * a 3 ^ 2 * b 1 ^ 2 + a 2 * a 3 ^ 2 * b 1 + a 2 * a 3 * b 0 * b 1 + a 2 * a 3 * b 1 ^ 2 - 2 * a 2 * a 3
      * b 1 * b 2 * b 3 + a 2 * a 3 * b 1 * b 2 + a 2 * a 3 * b 1 * b 3 + a 2 * a 3 * b 1 + a 2 * b 0 * b 1 * b 3 +
      a 2 * b 1 ^ 2 * b 3 + a 2 * b 1 * b 3 ^ 2 + a 2 * b 1 * b 3 + a 3 ^ 2 * b 0 * b 1 * b 2 + a 3 ^ 2 * b 1 ^ 2 *
      b 2 + a 3 ^ 2 * b 1 * b 2 ^ 2 + a 3 ^ 2 * b 1 * b 2 + a 3 * b 0 * b 1 * b 2 + a 3 * b 1 ^ 2 * b 2 + a 3 * b 1
      * b 2 ^ 2 + a 3 * b 1 * b 2

def y9_1 (a b : Fin 4 → ℝ) : ℝ := a 1 * a 2 * b 1 * b 3 + a 1 * a 2 * b 2 * b 3 + a 1 * a 3 * b 1 * b 2 + a 1 * a 3
      * b 2 * b 3 + a 2 * a 3 * b 1 * b 2 + a 2 * a 3 * b 1 * b 3

def y9_2 (a b : Fin 4 → ℝ) : ℝ := a 0 * a 2 * b 0 * b 3 + a 0 * a 2 * b 3 ^ 2 + a 0 * a 2 * b 3 + a 0 * a 3 * b 0 *
      b 2 + a 0 * a 3 * b 2 ^ 2 + a 0 * a 3 * b 2 + a 2 ^ 2 * b 0 * b 3 + a 2 ^ 2 * b 3 ^ 2 + a 2 ^ 2 * b 3 - 2 * a
      2 * a 3 * b 2 * b 3 + a 2 * b 0 * b 3 + a 2 * b 3 ^ 2 + a 2 * b 3 + a 3 ^ 2 * b 0 * b 2 + a 3 ^ 2 * b 2 ^ 2 +
      a 3 ^ 2 * b 2 + a 3 * b 0 * b 2 + a 3 * b 2 ^ 2 + a 3 * b 2

def y9_3 (a b : Fin 4 → ℝ) : ℝ := a 0 * a 1 * b 0 * b 3 + a 0 * a 1 * b 3 ^ 2 + a 0 * a 1 * b 3 + a 0 * a 3 * b 0 *
      b 1 + a 0 * a 3 * b 1 ^ 2 + a 0 * a 3 * b 1 + a 1 ^ 2 * b 0 * b 3 + a 1 ^ 2 * b 3 ^ 2 + a 1 ^ 2 * b 3 - 2 * a
      1 * a 3 * b 1 * b 3 + a 1 * b 0 * b 3 + a 1 * b 3 ^ 2 + a 1 * b 3 + a 3 ^ 2 * b 0 * b 1 + a 3 ^ 2 * b 1 ^ 2 +
      a 3 ^ 2 * b 1 + a 3 * b 0 * b 1 + a 3 * b 1 ^ 2 + a 3 * b 1

def y9_4 (a b : Fin 4 → ℝ) : ℝ := a 0 * a 1 * b 0 * b 2 + a 0 * a 1 * b 2 ^ 2 + a 0 * a 1 * b 2 + a 0 * a 2 * b 0 *
      b 1 + a 0 * a 2 * b 1 ^ 2 + a 0 * a 2 * b 1 + a 1 ^ 2 * b 0 * b 2 + a 1 ^ 2 * b 2 ^ 2 + a 1 ^ 2 * b 2 - 2 * a
      1 * a 2 * b 1 * b 2 + a 1 * b 0 * b 2 + a 1 * b 2 ^ 2 + a 1 * b 2 + a 2 ^ 2 * b 0 * b 1 + a 2 ^ 2 * b 1 ^ 2 +
      a 2 ^ 2 * b 1 + a 2 * b 0 * b 1 + a 2 * b 1 ^ 2 + a 2 * b 1

def y10_0 (a b : Fin 4 → ℝ) : ℝ := - a 0 ^ 2 * b 1 * b 2 + a 0 * a 1 * b 0 * b 2 - a 0 * a 1 * b 1 * b 2 + a 0 * a
      1 * b 2 ^ 2 + a 0 * a 1 * b 2 * b 3 + a 0 * a 1 * b 2 + a 0 * a 2 * b 0 * b 1 + a 0 * a 2 * b 1 ^ 2 - a 0 * a
      2 * b 1 * b 2 + a 0 * a 2 * b 1 * b 3 + a 0 * a 2 * b 1 - 2 * a 0 * a 3 * b 1 * b 2 - a 0 * b 1 * b 2 + a 1 ^
      2 * b 0 * b 2 + a 1 ^ 2 * b 2 ^ 2 + a 1 ^ 2 * b 2 * b 3 + a 1 ^ 2 * b 2 - a 1 * a 2 * b 0 ^ 2 - a 1 * a 2 * b
      0 * b 1 - a 1 * a 2 * b 0 * b 2 - 2 * a 1 * a 2 * b 0 * b 3 - a 1 * a 2 * b 0 - 2 * a 1 * a 2 * b 1 * b 2 - a
      1 * a 2 * b 1 * b 3 - a 1 * a 2 * b 2 * b 3 - a 1 * a 2 * b 3 ^ 2 - a 1 * a 2 * b 3 + a 1 * a 3 * b 0 * b 2 -
      a 1 * a 3 * b 1 * b 2 + a 1 * a 3 * b 2 ^ 2 + a 1 * a 3 * b 2 * b 3 + a 1 * a 3 * b 2 + a 1 * b 0 * b 2 + a 1
      * b 2 ^ 2 + a 1 * b 2 * b 3 + a 1 * b 2 + a 2 ^ 2 * b 0 * b 1 + a 2 ^ 2 * b 1 ^ 2 + a 2 ^ 2 * b 1 * b 3 + a 2
      ^ 2 * b 1 + a 2 * a 3 * b 0 * b 1 + a 2 * a 3 * b 1 ^ 2 - a 2 * a 3 * b 1 * b 2 + a 2 * a 3 * b 1 * b 3 + a 2
      * a 3 * b 1 + a 2 * b 0 * b 1 + a 2 * b 1 ^ 2 + a 2 * b 1 * b 3 + a 2 * b 1 - a 3 ^ 2 * b 1 * b 2 - a 3 * b 1
      * b 2

def y11_0 (a b : Fin 4 → ℝ) : ℝ := a 0 ^ 2 * b 1 * b 3 + a 0 ^ 2 * b 2 * b 3 + a 0 ^ 2 * b 3 ^ 2 + a 0 ^ 2 * b 3 -
      a 0 * a 1 * b 0 * b 3 + a 0 * a 1 * b 1 * b 3 + a 0 * a 1 * b 2 * b 3 + a 0 * a 1 * b 3 ^ 2 + a 0 * a 1 * b 3
      - a 0 * a 2 * b 0 * b 3 + a 0 * a 2 * b 1 * b 3 + a 0 * a 2 * b 2 * b 3 + a 0 * a 2 * b 3 ^ 2 + a 0 * a 2 * b
      3 - a 0 * a 3 * b 0 * b 1 - a 0 * a 3 * b 0 * b 2 - 2 * a 0 * a 3 * b 0 * b 3 - a 0 * a 3 * b 1 ^ 2 - 2 * a 0
      * a 3 * b 1 * b 2 - a 0 * a 3 * b 1 * b 3 - a 0 * a 3 * b 1 - a 0 * a 3 * b 2 ^ 2 - a 0 * a 3 * b 2 * b 3 - a
      0 * a 3 * b 2 + a 0 * b 1 * b 3 + a 0 * b 2 * b 3 + a 0 * b 3 ^ 2 + a 0 * b 3 - a 1 ^ 2 * b 0 * b 3 - 2 * a 1
      * a 2 * b 0 * b 3 + a 1 * a 3 * b 0 ^ 2 + a 1 * a 3 * b 0 * b 1 + a 1 * a 3 * b 0 * b 2 - a 1 * a 3 * b 0 * b
      3 + a 1 * a 3 * b 0 - a 1 * b 0 * b 3 - a 2 ^ 2 * b 0 * b 3 + a 2 * a 3 * b 0 ^ 2 + a 2 * a 3 * b 0 * b 1 + a
      2 * a 3 * b 0 * b 2 - a 2 * a 3 * b 0 * b 3 + a 2 * a 3 * b 0 - a 2 * b 0 * b 3 + a 3 ^ 2 * b 0 ^ 2 + a 3 ^ 2
      * b 0 * b 1 + a 3 ^ 2 * b 0 * b 2 + a 3 ^ 2 * b 0 + a 3 * b 0 ^ 2 + a 3 * b 0 * b 1 + a 3 * b 0 * b 2 + a 3 *
      b 0

def y12_0 (a b : Fin 4 → ℝ) : ℝ := - a 0 ^ 2 * b 1 * b 3 + a 0 * a 1 * b 0 * b 3 - a 0 * a 1 * b 1 * b 3 + a 0 * a
      1 * b 2 * b 3 + a 0 * a 1 * b 3 ^ 2 + a 0 * a 1 * b 3 - 2 * a 0 * a 2 * b 1 * b 3 + a 0 * a 3 * b 0 * b 1 + a
      0 * a 3 * b 1 ^ 2 + a 0 * a 3 * b 1 * b 2 - a 0 * a 3 * b 1 * b 3 + a 0 * a 3 * b 1 - a 0 * b 1 * b 3 + a 1 ^
      2 * b 0 * b 3 + a 1 ^ 2 * b 2 * b 3 + a 1 ^ 2 * b 3 ^ 2 + a 1 ^ 2 * b 3 + a 1 * a 2 * b 0 * b 3 - a 1 * a 2 *
      b 1 * b 3 + a 1 * a 2 * b 2 * b 3 + a 1 * a 2 * b 3 ^ 2 + a 1 * a 2 * b 3 - a 1 * a 3 * b 0 ^ 2 - a 1 * a 3 *
      b 0 * b 1 - 2 * a 1 * a 3 * b 0 * b 2 - a 1 * a 3 * b 0 * b 3 - a 1 * a 3 * b 0 - a 1 * a 3 * b 1 * b 2 - 2 *
      a 1 * a 3 * b 1 * b 3 - a 1 * a 3 * b 2 ^ 2 - a 1 * a 3 * b 2 * b 3 - a 1 * a 3 * b 2 + a 1 * b 0 * b 3 + a 1
      * b 2 * b 3 + a 1 * b 3 ^ 2 + a 1 * b 3 - a 2 ^ 2 * b 1 * b 3 + a 2 * a 3 * b 0 * b 1 + a 2 * a 3 * b 1 ^ 2 +
      a 2 * a 3 * b 1 * b 2 - a 2 * a 3 * b 1 * b 3 + a 2 * a 3 * b 1 - a 2 * b 1 * b 3 + a 3 ^ 2 * b 0 * b 1 + a 3
      ^ 2 * b 1 ^ 2 + a 3 ^ 2 * b 1 * b 2 + a 3 ^ 2 * b 1 + a 3 * b 0 * b 1 + a 3 * b 1 ^ 2 + a 3 * b 1 * b 2 + a 3
      * b 1

def y13_0 (a b : Fin 4 → ℝ) : ℝ := - a 0 ^ 2 * b 2 * b 3 - 2 * a 0 * a 1 * b 2 * b 3 + a 0 * a 2 * b 0 * b 3 + a 0
      * a 2 * b 1 * b 3 - a 0 * a 2 * b 2 * b 3 + a 0 * a 2 * b 3 ^ 2 + a 0 * a 2 * b 3 + a 0 * a 3 * b 0 * b 2 + a
      0 * a 3 * b 1 * b 2 + a 0 * a 3 * b 2 ^ 2 - a 0 * a 3 * b 2 * b 3 + a 0 * a 3 * b 2 - a 0 * b 2 * b 3 - a 1 ^
      2 * b 2 * b 3 + a 1 * a 2 * b 0 * b 3 + a 1 * a 2 * b 1 * b 3 - a 1 * a 2 * b 2 * b 3 + a 1 * a 2 * b 3 ^ 2 +
      a 1 * a 2 * b 3 + a 1 * a 3 * b 0 * b 2 + a 1 * a 3 * b 1 * b 2 + a 1 * a 3 * b 2 ^ 2 - a 1 * a 3 * b 2 * b 3
      + a 1 * a 3 * b 2 - a 1 * b 2 * b 3 + a 2 ^ 2 * b 0 * b 3 + a 2 ^ 2 * b 1 * b 3 + a 2 ^ 2 * b 3 ^ 2 + a 2 ^ 2
      * b 3 - a 2 * a 3 * b 0 ^ 2 - 2 * a 2 * a 3 * b 0 * b 1 - a 2 * a 3 * b 0 * b 2 - a 2 * a 3 * b 0 * b 3 - a 2
      * a 3 * b 0 - a 2 * a 3 * b 1 ^ 2 - a 2 * a 3 * b 1 * b 2 - a 2 * a 3 * b 1 * b 3 - a 2 * a 3 * b 1 - 2 * a 2
      * a 3 * b 2 * b 3 + a 2 * b 0 * b 3 + a 2 * b 1 * b 3 + a 2 * b 3 ^ 2 + a 2 * b 3 + a 3 ^ 2 * b 0 * b 2 + a 3
      ^ 2 * b 1 * b 2 + a 3 ^ 2 * b 2 ^ 2 + a 3 ^ 2 * b 2 + a 3 * b 0 * b 2 + a 3 * b 1 * b 2 + a 3 * b 2 ^ 2 + a 3
      * b 2

/-- Table of two `top`s, times `(1 + tot a) (1 + tot b)`. -/
def Z2 (a b q : Fin 4 → ℝ) : Three.Tab :=
  ![y0_0 a b + y0_1 a b * q 0 + y0_2 a b * q 1 + y0_3 a b * q 2 + y0_4 a b * q 3 + y0_5 a b * q 0 * q 1 + y0_6 a b
      * q 0 * q 2 + y0_7 a b * q 0 * q 3 + y0_8 a b * q 1 * q 2 + y0_9 a b * q 1 * q 3 + y0_10 a b * q 2 * q 3,
    y1_0 a b + y1_1 a b * q 0 + y1_2 a b * q 1 + y1_3 a b * q 2 + y1_4 a b * q 3,
    y2_0 a b + y2_1 a b * q 0 + y2_2 a b * q 1 + y2_3 a b * q 2 + y2_4 a b * q 3,
    y3_0 a b + y3_1 a b * q 0 + y3_2 a b * q 1 + y3_3 a b * q 2 + y3_4 a b * q 3,
    y4_0 a b,
    y5_0 a b + y5_1 a b * q 0 + y5_2 a b * q 1 + y5_3 a b * q 2 + y5_4 a b * q 3,
    y6_0 a b + y6_1 a b * q 0 + y6_2 a b * q 1 + y6_3 a b * q 2 + y6_4 a b * q 3,
    y7_0 a b,
    y8_0 a b + y8_1 a b * q 0 + y8_2 a b * q 1 + y8_3 a b * q 2 + y8_4 a b * q 3,
    y9_0 a b + y9_1 a b * q 0 + y9_2 a b * q 1 + y9_3 a b * q 2 + y9_4 a b * q 3,
    y10_0 a b,
    y11_0 a b,
    y12_0 a b,
    y13_0 a b,
    0]

theorem Z2_eq (a b q : Fin 4 → ℝ) : (1 + tot a) • Z1 b (q + a) - tmul (Lam a) (Z1 b q) = Z2 a b q := by
  rw [Three.tmul_eq]
  funext k
  fin_cases k <;> simp [Z2, Z1, Lam, tot, y0_0, y0_1, y0_2, y0_3, y0_4, y0_5, y0_6, y0_7, y0_8, y0_9, y0_10, y1_0,
      y1_1, y1_2, y1_3, y1_4, y2_0, y2_1, y2_2, y2_3, y2_4, y3_0, y3_1, y3_2, y3_3, y3_4, y4_0, y5_0, y5_1, y5_2,
      y5_3, y5_4, y6_0, y6_1, y6_2, y6_3, y6_4, y7_0, y8_0, y8_1, y8_2, y8_3, y8_4, y9_0, y9_1, y9_2, y9_3, y9_4,
      y10_0, y11_0, y12_0, y13_0] <;> ring

theorem tmul_smul_right (T S : Three.Tab) (c : ℝ) : tmul T (c • S) = c • tmul T S := by
  rw [Three.tmul_eq, Three.tmul_eq]
  funext k
  fin_cases k <;> simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.smul_cons] <;> simp <;> ring

theorem tabOp2 {a b : Fin 4 → ℝ} (ha : 1 + tot a ≠ 0) (hb : 1 + tot b ≠ 0) (q : Fin 4 → ℝ) :
    tabOp [Op.top a, Op.top b] q = (1 / ((1 + tot a) * (1 + tot b))) • Z2 a b q := by
  change tabOp [Op.top b] (q + a) - (1 / (1 + tot a)) • tmul (Lam a) (tabOp [Op.top b] q) = _
  rw [tabOp1 hb, tabOp1 hb, ← Z2_eq, tmul_smul_right, smul_sub, smul_smul, smul_smul,
    show 1 / ((1 + tot a) * (1 + tot b)) * (1 + tot a) = 1 / (1 + tot b) by field_simp,
    show 1 / (1 + tot a) * (1 / (1 + tot b)) = 1 / ((1 + tot a) * (1 + tot b)) by field_simp]

end Stars
