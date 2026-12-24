import Stars.BaseCases.TwoLeavesLists

/-!
# Two leaves: the coefficient of the monomial number 44, split by the powers of `a 0`
-/

open KGW
namespace Stars

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def h44_cn_0_0 (a b : Fin 4 → ℝ) : ℝ := a 1 ^ 2 * b 2 ^ 2 + 2 * a 1 ^ 2 * b 2 * b 3 + a 1 ^ 2 * b 2 + a 1 ^ 2 * b 3
      ^ 2 + a 1 ^ 2 * b 3 - 2 * a 1 * a 2 * b 0 * b 2 - 2 * a 1 * a 2 * b 0 * b 3 - 2 * a 1 * a 2 * b 1 * b 2 - 2 *
      a 1 * a 2 * b 1 * b 3 - 2 * a 1 * a 3 * b 0 * b 2 - 2 * a 1 * a 3 * b 0 * b 3 - 2 * a 1 * a 3 * b 1 * b 2 - 2
      * a 1 * a 3 * b 1 * b 3 + a 1 * b 2 ^ 2 + 2 * a 1 * b 2 * b 3 + a 1 * b 2 + a 1 * b 3 ^ 2 + a 1 * b 3 + a 2 ^
      2 * b 0 ^ 2 + 2 * a 2 ^ 2 * b 0 * b 1 + a 2 ^ 2 * b 0 + a 2 ^ 2 * b 1 ^ 2 + a 2 ^ 2 * b 1 + 2 * a 2 * a 3 * b
      0 ^ 2 + 4 * a 2 * a 3 * b 0 * b 1 + 2 * a 2 * a 3 * b 0 + 2 * a 2 * a 3 * b 1 ^ 2 + 2 * a 2 * a 3 * b 1 + a 2
      * b 0 ^ 2 + 2 * a 2 * b 0 * b 1 + a 2 * b 0 + a 2 * b 1 ^ 2 + a 2 * b 1 + a 3 ^ 2 * b 0 ^ 2 + 2 * a 3 ^ 2 * b
      0 * b 1 + a 3 ^ 2 * b 0 + a 3 ^ 2 * b 1 ^ 2 + a 3 ^ 2 * b 1 + a 3 * b 0 ^ 2 + 2 * a 3 * b 0 * b 1 + a 3 * b 0
      + a 3 * b 1 ^ 2 + a 3 * b 1

def h44_cn_0_1 (a b : Fin 4 → ℝ) : ℝ := 2 * a 1 * b 2 ^ 2 + 4 * a 1 * b 2 * b 3 + 2 * a 1 * b 2 + 2 * a 1 * b 3 ^ 2
      + 2 * a 1 * b 3 - 2 * a 2 * b 0 * b 2 - 2 * a 2 * b 0 * b 3 - 2 * a 2 * b 1 * b 2 - 2 * a 2 * b 1 * b 3 - 2 *
      a 3 * b 0 * b 2 - 2 * a 3 * b 0 * b 3 - 2 * a 3 * b 1 * b 2 - 2 * a 3 * b 1 * b 3 + b 2 ^ 2 + 2 * b 2 * b 3 +
      b 2 + b 3 ^ 2 + b 3

def h44_cn_0_2 (a b : Fin 4 → ℝ) : ℝ := b 2 ^ 2 + 2 * b 2 * b 3 + b 2 + b 3 ^ 2 + b 3

theorem h44_cn_0 (a b : Fin 4 → ℝ) : cn_0 a b = a 0 ^ 0 * h44_cn_0_0 a b + a 0 ^ 1 * h44_cn_0_1 a b + a 0 ^ 2 *
      h44_cn_0_2 a b := by
  simp only [cn_0_eq, h44_cn_0_0, h44_cn_0_1, h44_cn_0_2]
  ring

def h44_cr_0_0 (a b : Fin 4 → ℝ) : ℝ := a 1 ^ 2 * a 2 * a 3 * b 0 ^ 2 + a 1 ^ 2 * a 2 * a 3 * b 0 + a 1 ^ 2 * a 2 *
      b 0 ^ 2 * b 3 + a 1 ^ 2 * a 2 * b 0 * b 3 ^ 2 + 2 * a 1 ^ 2 * a 2 * b 0 * b 3 + a 1 ^ 2 * a 3 * b 0 ^ 2 * b 2
      + a 1 ^ 2 * a 3 * b 0 * b 2 ^ 2 + 2 * a 1 ^ 2 * a 3 * b 0 * b 2 + a 1 ^ 2 * b 0 ^ 2 * b 2 * b 3 + a 1 ^ 2 * b
      0 * b 2 ^ 2 * b 3 + a 1 ^ 2 * b 0 * b 2 * b 3 ^ 2 + a 1 ^ 2 * b 0 * b 2 * b 3 + a 1 * a 2 ^ 2 * a 3 * b 0 ^ 2
      + a 1 * a 2 ^ 2 * a 3 * b 0 + a 1 * a 2 ^ 2 * b 0 ^ 2 * b 3 + a 1 * a 2 ^ 2 * b 0 * b 3 ^ 2 + 2 * a 1 * a 2 ^
      2 * b 0 * b 3 + a 1 * a 2 * a 3 ^ 2 * b 0 ^ 2 + a 1 * a 2 * a 3 ^ 2 * b 0 + a 1 * a 2 * a 3 * b 0 ^ 2 - 2 * a
      1 * a 2 * a 3 * b 0 * b 1 * b 2 - 2 * a 1 * a 2 * a 3 * b 0 * b 1 * b 3 - 2 * a 1 * a 2 * a 3 * b 0 * b 2 * b
      3 + 2 * a 1 * a 2 * a 3 * b 0 * b 2 + 2 * a 1 * a 2 * a 3 * b 0 * b 3 + a 1 * a 2 * a 3 * b 0 + 2 * a 1 * a 2
      * b 0 ^ 2 * b 3 - 2 * a 1 * a 2 * b 0 * b 1 * b 2 * b 3 + 2 * a 1 * a 2 * b 0 * b 1 * b 3 + 2 * a 1 * a 2 * b
      0 * b 2 * b 3 + 2 * a 1 * a 2 * b 0 * b 3 ^ 2 + 2 * a 1 * a 2 * b 0 * b 3 + a 1 * a 3 ^ 2 * b 0 ^ 2 * b 2 + a
      1 * a 3 ^ 2 * b 0 * b 2 ^ 2 + 2 * a 1 * a 3 ^ 2 * b 0 * b 2 + 2 * a 1 * a 3 * b 0 ^ 2 * b 2 - 2 * a 1 * a 3 *
      b 0 * b 1 * b 2 * b 3 + 2 * a 1 * a 3 * b 0 * b 1 * b 2 + 2 * a 1 * a 3 * b 0 * b 2 ^ 2 + 2 * a 1 * a 3 * b 0
      * b 2 * b 3 + 2 * a 1 * a 3 * b 0 * b 2 + a 1 * b 0 ^ 2 * b 2 * b 3 + a 1 * b 0 * b 2 ^ 2 * b 3 + a 1 * b 0 *
      b 2 * b 3 ^ 2 + a 1 * b 0 * b 2 * b 3 + a 2 ^ 2 * a 3 * b 0 ^ 2 * b 1 + a 2 ^ 2 * a 3 * b 0 * b 1 ^ 2 + a 2 ^
      2 * b 0 ^ 2 * b 1 * b 3 + a 2 ^ 2 * b 0 * b 1 ^ 2 * b 3 + a 2 ^ 2 * b 0 * b 1 * b 3 ^ 2 + a 2 ^ 2 * b 0 * b 1
      * b 3 + a 2 * a 3 ^ 2 * b 0 ^ 2 * b 1 + a 2 * a 3 ^ 2 * b 0 * b 1 ^ 2 - 2 * a 2 * a 3 * b 0 * b 1 * b 2 * b 3
      + a 2 * b 0 ^ 2 * b 1 * b 3 + a 2 * b 0 * b 1 ^ 2 * b 3 + a 2 * b 0 * b 1 * b 3 ^ 2 + a 2 * b 0 * b 1 * b 3 +
      a 3 ^ 2 * b 0 ^ 2 * b 1 * b 2 + a 3 ^ 2 * b 0 * b 1 ^ 2 * b 2 + a 3 ^ 2 * b 0 * b 1 * b 2 ^ 2 + a 3 ^ 2 * b 0
      * b 1 * b 2 + a 3 * b 0 ^ 2 * b 1 * b 2 + a 3 * b 0 * b 1 ^ 2 * b 2 + a 3 * b 0 * b 1 * b 2 ^ 2 + a 3 * b 0 *
      b 1 * b 2

def h44_cr_0_1 (a b : Fin 4 → ℝ) : ℝ := a 1 ^ 2 * a 2 * b 3 ^ 2 + a 1 ^ 2 * a 2 * b 3 + a 1 ^ 2 * a 3 * b 2 ^ 2 + a
      1 ^ 2 * a 3 * b 2 + a 1 ^ 2 * b 2 ^ 2 * b 3 + a 1 ^ 2 * b 2 * b 3 ^ 2 + a 1 * a 2 ^ 2 * b 3 ^ 2 + a 1 * a 2 ^
      2 * b 3 - 2 * a 1 * a 2 * a 3 * b 0 * b 1 - 2 * a 1 * a 2 * a 3 * b 0 * b 2 - 2 * a 1 * a 2 * a 3 * b 0 * b 3
      - 2 * a 1 * a 2 * a 3 * b 1 * b 2 - 2 * a 1 * a 2 * a 3 * b 1 * b 3 - 2 * a 1 * a 2 * a 3 * b 2 * b 3 - 2 * a
      1 * a 2 * b 0 * b 1 * b 3 - 2 * a 1 * a 2 * b 0 * b 2 * b 3 + 2 * a 1 * a 2 * b 0 * b 3 - 2 * a 1 * a 2 * b 1
      * b 2 * b 3 + 2 * a 1 * a 2 * b 1 * b 3 + a 1 * a 2 * b 3 ^ 2 + a 1 * a 2 * b 3 + a 1 * a 3 ^ 2 * b 2 ^ 2 + a
      1 * a 3 ^ 2 * b 2 - 2 * a 1 * a 3 * b 0 * b 1 * b 2 - 2 * a 1 * a 3 * b 0 * b 2 * b 3 + 2 * a 1 * a 3 * b 0 *
      b 2 - 2 * a 1 * a 3 * b 1 * b 2 * b 3 + 2 * a 1 * a 3 * b 1 * b 2 + a 1 * a 3 * b 2 ^ 2 + a 1 * a 3 * b 2 - 2
      * a 1 * b 0 * b 1 * b 2 * b 3 + a 2 ^ 2 * a 3 * b 1 ^ 2 + a 2 ^ 2 * a 3 * b 1 + a 2 ^ 2 * b 1 ^ 2 * b 3 + a 2
      ^ 2 * b 1 * b 3 ^ 2 + 2 * a 2 ^ 2 * b 1 * b 3 + a 2 * a 3 ^ 2 * b 1 ^ 2 + a 2 * a 3 ^ 2 * b 1 - 2 * a 2 * a 3
      * b 0 * b 1 * b 2 - 2 * a 2 * a 3 * b 0 * b 1 * b 3 + a 2 * a 3 * b 1 ^ 2 - 2 * a 2 * a 3 * b 1 * b 2 * b 3 +
      2 * a 2 * a 3 * b 1 * b 2 + 2 * a 2 * a 3 * b 1 * b 3 + a 2 * a 3 * b 1 - 2 * a 2 * b 0 * b 1 * b 2 * b 3 + 2
      * a 2 * b 0 * b 1 * b 3 + 2 * a 2 * b 1 ^ 2 * b 3 + 2 * a 2 * b 1 * b 2 * b 3 + 2 * a 2 * b 1 * b 3 ^ 2 + 2 *
      a 2 * b 1 * b 3 + a 3 ^ 2 * b 1 ^ 2 * b 2 + a 3 ^ 2 * b 1 * b 2 ^ 2 + 2 * a 3 ^ 2 * b 1 * b 2 - 2 * a 3 * b 0
      * b 1 * b 2 * b 3 + 2 * a 3 * b 0 * b 1 * b 2 + 2 * a 3 * b 1 ^ 2 * b 2 + 2 * a 3 * b 1 * b 2 ^ 2 + 2 * a 3 *
      b 1 * b 2 * b 3 + 2 * a 3 * b 1 * b 2 + b 1 ^ 2 * b 2 * b 3 + b 1 * b 2 ^ 2 * b 3 + b 1 * b 2 * b 3 ^ 2 + b 1
      * b 2 * b 3

def h44_cr_0_2 (a b : Fin 4 → ℝ) : ℝ := a 1 * a 2 * b 3 ^ 2 + a 1 * a 2 * b 3 + a 1 * a 3 * b 2 ^ 2 + a 1 * a 3 * b
      2 + a 1 * b 2 ^ 2 * b 3 + a 1 * b 2 * b 3 ^ 2 + a 2 * a 3 * b 1 ^ 2 + a 2 * a 3 * b 1 + a 2 * b 1 ^ 2 * b 3 +
      a 2 * b 1 * b 3 ^ 2 + 2 * a 2 * b 1 * b 3 + a 3 * b 1 ^ 2 * b 2 + a 3 * b 1 * b 2 ^ 2 + 2 * a 3 * b 1 * b 2 +
      b 1 ^ 2 * b 2 * b 3 + b 1 * b 2 ^ 2 * b 3 + b 1 * b 2 * b 3 ^ 2 + b 1 * b 2 * b 3

theorem h44_cr_0 (a b : Fin 4 → ℝ) : cr_0 a b = a 0 ^ 0 * h44_cr_0_0 a b + a 0 ^ 1 * h44_cr_0_1 a b + a 0 ^ 2 *
      h44_cr_0_2 a b := by
  simp only [cr_0_eq, h44_cr_0_0, h44_cr_0_1, h44_cr_0_2]
  ring

def h44_cw_0_0 (a b : Fin 4 → ℝ) : ℝ := a 1 ^ 2 * a 2 * b 0 ^ 2 + a 1 ^ 2 * a 2 * b 0 + a 1 ^ 2 * a 3 * b 0 ^ 2 + a
      1 ^ 2 * a 3 * b 0 + a 1 ^ 2 * b 0 ^ 2 * b 2 + a 1 ^ 2 * b 0 ^ 2 * b 3 + a 1 ^ 2 * b 0 ^ 2 + a 1 ^ 2 * b 0 * b
      2 ^ 2 + 2 * a 1 ^ 2 * b 0 * b 2 * b 3 + 2 * a 1 ^ 2 * b 0 * b 2 + a 1 ^ 2 * b 0 * b 3 ^ 2 + 2 * a 1 ^ 2 * b 0
      * b 3 + a 1 ^ 2 * b 0 + a 1 * a 2 ^ 2 * b 0 ^ 2 + a 1 * a 2 ^ 2 * b 0 + 2 * a 1 * a 2 * a 3 * b 0 ^ 2 + 2 * a
      1 * a 2 * a 3 * b 0 + 2 * a 1 * a 2 * b 0 ^ 2 - 2 * a 1 * a 2 * b 0 * b 1 * b 2 - 2 * a 1 * a 2 * b 0 * b 1 *
      b 3 + 2 * a 1 * a 2 * b 0 * b 2 + 2 * a 1 * a 2 * b 0 * b 3 + 2 * a 1 * a 2 * b 0 + a 1 * a 3 ^ 2 * b 0 ^ 2 +
      a 1 * a 3 ^ 2 * b 0 + 2 * a 1 * a 3 * b 0 ^ 2 - 2 * a 1 * a 3 * b 0 * b 1 * b 2 - 2 * a 1 * a 3 * b 0 * b 1 *
      b 3 + 2 * a 1 * a 3 * b 0 * b 2 + 2 * a 1 * a 3 * b 0 * b 3 + 2 * a 1 * a 3 * b 0 + a 1 * b 0 ^ 2 * b 2 + a 1
      * b 0 ^ 2 * b 3 + a 1 * b 0 ^ 2 + a 1 * b 0 * b 2 ^ 2 + 2 * a 1 * b 0 * b 2 * b 3 + 2 * a 1 * b 0 * b 2 + a 1
      * b 0 * b 3 ^ 2 + 2 * a 1 * b 0 * b 3 + a 1 * b 0 + a 2 ^ 2 * b 0 ^ 2 * b 1 + a 2 ^ 2 * b 0 * b 1 ^ 2 + 2 * a
      2 * a 3 * b 0 ^ 2 * b 1 + 2 * a 2 * a 3 * b 0 * b 1 ^ 2 + a 2 * b 0 ^ 2 * b 1 + a 2 * b 0 * b 1 ^ 2 + a 3 ^ 2
      * b 0 ^ 2 * b 1 + a 3 ^ 2 * b 0 * b 1 ^ 2 + a 3 * b 0 ^ 2 * b 1 + a 3 * b 0 * b 1 ^ 2

def h44_cw_0_1 (a b : Fin 4 → ℝ) : ℝ := a 1 ^ 2 * b 2 ^ 2 + 2 * a 1 ^ 2 * b 2 * b 3 + a 1 ^ 2 * b 2 + a 1 ^ 2 * b 3
      ^ 2 + a 1 ^ 2 * b 3 - 2 * a 1 * a 2 * b 0 * b 1 - 2 * a 1 * a 2 * b 0 * b 2 - 2 * a 1 * a 2 * b 0 * b 3 - 2 *
      a 1 * a 2 * b 1 * b 2 - 2 * a 1 * a 2 * b 1 * b 3 - 2 * a 1 * a 3 * b 0 * b 1 - 2 * a 1 * a 3 * b 0 * b 2 - 2
      * a 1 * a 3 * b 0 * b 3 - 2 * a 1 * a 3 * b 1 * b 2 - 2 * a 1 * a 3 * b 1 * b 3 - 2 * a 1 * b 0 * b 1 * b 2 -
      2 * a 1 * b 0 * b 1 * b 3 - 2 * a 1 * b 0 * b 1 + a 2 ^ 2 * b 1 ^ 2 + a 2 ^ 2 * b 1 + 2 * a 2 * a 3 * b 1 ^ 2
      + 2 * a 2 * a 3 * b 1 - 2 * a 2 * b 0 * b 1 * b 2 - 2 * a 2 * b 0 * b 1 * b 3 + 2 * a 2 * b 1 ^ 2 + 2 * a 2 *
      b 1 * b 2 + 2 * a 2 * b 1 * b 3 + 2 * a 2 * b 1 + a 3 ^ 2 * b 1 ^ 2 + a 3 ^ 2 * b 1 - 2 * a 3 * b 0 * b 1 * b
      2 - 2 * a 3 * b 0 * b 1 * b 3 + 2 * a 3 * b 1 ^ 2 + 2 * a 3 * b 1 * b 2 + 2 * a 3 * b 1 * b 3 + 2 * a 3 * b 1
      + b 1 ^ 2 * b 2 + b 1 ^ 2 * b 3 + b 1 ^ 2 + b 1 * b 2 ^ 2 + 2 * b 1 * b 2 * b 3 + 2 * b 1 * b 2 + b 1 * b 3 ^
      2 + 2 * b 1 * b 3 + b 1

def h44_cw_0_2 (a b : Fin 4 → ℝ) : ℝ := a 1 * b 2 ^ 2 + 2 * a 1 * b 2 * b 3 + a 1 * b 2 + a 1 * b 3 ^ 2 + a 1 * b 3
      + a 2 * b 1 ^ 2 + a 2 * b 1 + a 3 * b 1 ^ 2 + a 3 * b 1 + b 1 ^ 2 * b 2 + b 1 ^ 2 * b 3 + b 1 ^ 2 + b 1 * b 2
      ^ 2 + 2 * b 1 * b 2 * b 3 + 2 * b 1 * b 2 + b 1 * b 3 ^ 2 + 2 * b 1 * b 3 + b 1

theorem h44_cw_0 (a b : Fin 4 → ℝ) : cw_0 a b = a 0 ^ 0 * h44_cw_0_0 a b + a 0 ^ 1 * h44_cw_0_1 a b + a 0 ^ 2 *
      h44_cw_0_2 a b := by
  simp only [cw_0_eq, h44_cw_0_0, h44_cw_0_1, h44_cw_0_2]
  ring

def h44_cz_0_0 (a b : Fin 4 → ℝ) : ℝ := a 1 ^ 2 * a 2 * b 3 ^ 2 + a 1 ^ 2 * a 2 * b 3 + a 1 ^ 2 * a 3 * b 2 ^ 2 + a
      1 ^ 2 * a 3 * b 2 + a 1 ^ 2 * b 2 ^ 2 * b 3 + a 1 ^ 2 * b 2 * b 3 ^ 2 + a 1 * a 2 ^ 2 * b 3 ^ 2 + a 1 * a 2 ^
      2 * b 3 - 2 * a 1 * a 2 * a 3 * b 0 * b 2 - 2 * a 1 * a 2 * a 3 * b 0 * b 3 - 2 * a 1 * a 2 * a 3 * b 1 * b 2
      - 2 * a 1 * a 2 * a 3 * b 1 * b 3 - 2 * a 1 * a 2 * a 3 * b 2 * b 3 - 2 * a 1 * a 2 * b 0 * b 2 * b 3 + 2 * a
      1 * a 2 * b 0 * b 3 - 2 * a 1 * a 2 * b 1 * b 2 * b 3 + 2 * a 1 * a 2 * b 1 * b 3 + 2 * a 1 * a 2 * b 3 ^ 2 +
      2 * a 1 * a 2 * b 3 + a 1 * a 3 ^ 2 * b 2 ^ 2 + a 1 * a 3 ^ 2 * b 2 - 2 * a 1 * a 3 * b 0 * b 2 * b 3 + 2 * a
      1 * a 3 * b 0 * b 2 - 2 * a 1 * a 3 * b 1 * b 2 * b 3 + 2 * a 1 * a 3 * b 1 * b 2 + 2 * a 1 * a 3 * b 2 ^ 2 +
      2 * a 1 * a 3 * b 2 + a 1 * b 2 ^ 2 * b 3 + a 1 * b 2 * b 3 ^ 2 + a 2 ^ 2 * a 3 * b 0 ^ 2 + 2 * a 2 ^ 2 * a 3
      * b 0 * b 1 + a 2 ^ 2 * a 3 * b 0 + a 2 ^ 2 * a 3 * b 1 ^ 2 + a 2 ^ 2 * a 3 * b 1 + a 2 ^ 2 * b 0 ^ 2 * b 3 +
      2 * a 2 ^ 2 * b 0 * b 1 * b 3 + a 2 ^ 2 * b 0 * b 3 ^ 2 + 2 * a 2 ^ 2 * b 0 * b 3 + a 2 ^ 2 * b 1 ^ 2 * b 3 +
      a 2 ^ 2 * b 1 * b 3 ^ 2 + 2 * a 2 ^ 2 * b 1 * b 3 + a 2 ^ 2 * b 3 ^ 2 + a 2 ^ 2 * b 3 + a 2 * a 3 ^ 2 * b 0 ^
      2 + 2 * a 2 * a 3 ^ 2 * b 0 * b 1 + a 2 * a 3 ^ 2 * b 0 + a 2 * a 3 ^ 2 * b 1 ^ 2 + a 2 * a 3 ^ 2 * b 1 - 2 *
      a 2 * a 3 * b 0 * b 2 * b 3 - 2 * a 2 * a 3 * b 1 * b 2 * b 3 - 2 * a 2 * a 3 * b 2 * b 3 + a 2 * b 0 ^ 2 * b
      3 + 2 * a 2 * b 0 * b 1 * b 3 + a 2 * b 0 * b 3 ^ 2 + 2 * a 2 * b 0 * b 3 + a 2 * b 1 ^ 2 * b 3 + a 2 * b 1 *
      b 3 ^ 2 + 2 * a 2 * b 1 * b 3 + a 2 * b 3 ^ 2 + a 2 * b 3 + a 3 ^ 2 * b 0 ^ 2 * b 2 + 2 * a 3 ^ 2 * b 0 * b 1
      * b 2 + a 3 ^ 2 * b 0 * b 2 ^ 2 + 2 * a 3 ^ 2 * b 0 * b 2 + a 3 ^ 2 * b 1 ^ 2 * b 2 + a 3 ^ 2 * b 1 * b 2 ^ 2
      + 2 * a 3 ^ 2 * b 1 * b 2 + a 3 ^ 2 * b 2 ^ 2 + a 3 ^ 2 * b 2 + a 3 * b 0 ^ 2 * b 2 + 2 * a 3 * b 0 * b 1 * b
      2 + a 3 * b 0 * b 2 ^ 2 + 2 * a 3 * b 0 * b 2 + a 3 * b 1 ^ 2 * b 2 + a 3 * b 1 * b 2 ^ 2 + 2 * a 3 * b 1 * b
      2 + a 3 * b 2 ^ 2 + a 3 * b 2

def h44_cz_0_1 (a b : Fin 4 → ℝ) : ℝ := 2 * a 1 * a 2 * b 3 ^ 2 + 2 * a 1 * a 2 * b 3 + 2 * a 1 * a 3 * b 2 ^ 2 + 2
      * a 1 * a 3 * b 2 + 2 * a 1 * b 2 ^ 2 * b 3 + 2 * a 1 * b 2 * b 3 ^ 2 + a 2 ^ 2 * b 3 ^ 2 + a 2 ^ 2 * b 3 - 2
      * a 2 * a 3 * b 0 * b 2 - 2 * a 2 * a 3 * b 0 * b 3 - 2 * a 2 * a 3 * b 1 * b 2 - 2 * a 2 * a 3 * b 1 * b 3 -
      2 * a 2 * a 3 * b 2 * b 3 - 2 * a 2 * b 0 * b 2 * b 3 + 2 * a 2 * b 0 * b 3 - 2 * a 2 * b 1 * b 2 * b 3 + 2 *
      a 2 * b 1 * b 3 + 2 * a 2 * b 3 ^ 2 + 2 * a 2 * b 3 + a 3 ^ 2 * b 2 ^ 2 + a 3 ^ 2 * b 2 - 2 * a 3 * b 0 * b 2
      * b 3 + 2 * a 3 * b 0 * b 2 - 2 * a 3 * b 1 * b 2 * b 3 + 2 * a 3 * b 1 * b 2 + 2 * a 3 * b 2 ^ 2 + 2 * a 3 *
      b 2 + b 2 ^ 2 * b 3 + b 2 * b 3 ^ 2

def h44_cz_0_2 (a b : Fin 4 → ℝ) : ℝ := a 2 * b 3 ^ 2 + a 2 * b 3 + a 3 * b 2 ^ 2 + a 3 * b 2 + b 2 ^ 2 * b 3 + b 2
      * b 3 ^ 2

theorem h44_cz_0 (a b : Fin 4 → ℝ) : cz_0 a b = a 0 ^ 0 * h44_cz_0_0 a b + a 0 ^ 1 * h44_cz_0_1 a b + a 0 ^ 2 *
      h44_cz_0_2 a b := by
  simp only [cz_0_eq, h44_cz_0_0, h44_cz_0_1, h44_cz_0_2]
  ring

def h44_g0 (a b : Fin 4 → ℝ) : ℝ := a 1 ^ 2 * a 2 ^ 2 * b 0 ^ 2 * b 3 ^ 2 + a 1 ^ 2 * a 2 ^ 2 * b 0 ^ 2 * b 3 + a 1
      ^ 2 * a 2 ^ 2 * b 0 * b 3 ^ 2 + a 1 ^ 2 * a 2 ^ 2 * b 0 * b 3 - 2 * a 1 ^ 2 * a 2 * a 3 * b 0 ^ 2 * b 2 * b 3
      - 2 * a 1 ^ 2 * a 2 * a 3 * b 0 * b 2 * b 3 + a 1 ^ 2 * a 2 * b 0 ^ 2 * b 3 ^ 2 + a 1 ^ 2 * a 2 * b 0 ^ 2 * b
      3 + a 1 ^ 2 * a 2 * b 0 * b 3 ^ 2 + a 1 ^ 2 * a 2 * b 0 * b 3 + a 1 ^ 2 * a 3 ^ 2 * b 0 ^ 2 * b 2 ^ 2 + a 1 ^
      2 * a 3 ^ 2 * b 0 ^ 2 * b 2 + a 1 ^ 2 * a 3 ^ 2 * b 0 * b 2 ^ 2 + a 1 ^ 2 * a 3 ^ 2 * b 0 * b 2 + a 1 ^ 2 * a
      3 * b 0 ^ 2 * b 2 ^ 2 + a 1 ^ 2 * a 3 * b 0 ^ 2 * b 2 + a 1 ^ 2 * a 3 * b 0 * b 2 ^ 2 + a 1 ^ 2 * a 3 * b 0 *
      b 2 + a 1 * a 2 ^ 2 * b 0 ^ 2 * b 3 ^ 2 + a 1 * a 2 ^ 2 * b 0 ^ 2 * b 3 + a 1 * a 2 ^ 2 * b 0 * b 3 ^ 2 + a 1
      * a 2 ^ 2 * b 0 * b 3 - 2 * a 1 * a 2 * a 3 * b 0 ^ 2 * b 2 * b 3 - 2 * a 1 * a 2 * a 3 * b 0 * b 2 * b 3 + a
      1 * a 2 * b 0 ^ 2 * b 3 ^ 2 + a 1 * a 2 * b 0 ^ 2 * b 3 + a 1 * a 2 * b 0 * b 3 ^ 2 + a 1 * a 2 * b 0 * b 3 +
      a 1 * a 3 ^ 2 * b 0 ^ 2 * b 2 ^ 2 + a 1 * a 3 ^ 2 * b 0 ^ 2 * b 2 + a 1 * a 3 ^ 2 * b 0 * b 2 ^ 2 + a 1 * a 3
      ^ 2 * b 0 * b 2 + a 1 * a 3 * b 0 ^ 2 * b 2 ^ 2 + a 1 * a 3 * b 0 ^ 2 * b 2 + a 1 * a 3 * b 0 * b 2 ^ 2 + a 1
      * a 3 * b 0 * b 2

def h44_g1 (a b : Fin 4 → ℝ) : ℝ := - 2 * a 1 * a 2 ^ 2 * b 0 * b 1 * b 3 ^ 2 - 2 * a 1 * a 2 ^ 2 * b 0 * b 1 * b 3
      + 4 * a 1 * a 2 * a 3 * b 0 * b 1 * b 2 * b 3 - 2 * a 1 * a 2 * b 0 * b 1 * b 3 ^ 2 - 2 * a 1 * a 2 * b 0 * b
      1 * b 3 - 2 * a 1 * a 3 ^ 2 * b 0 * b 1 * b 2 ^ 2 - 2 * a 1 * a 3 ^ 2 * b 0 * b 1 * b 2 - 2 * a 1 * a 3 * b 0
      * b 1 * b 2 ^ 2 - 2 * a 1 * a 3 * b 0 * b 1 * b 2 + a 2 ^ 2 * b 1 ^ 2 * b 3 ^ 2 + a 2 ^ 2 * b 1 ^ 2 * b 3 + a
      2 ^ 2 * b 1 * b 3 ^ 2 + a 2 ^ 2 * b 1 * b 3 - 2 * a 2 * a 3 * b 1 ^ 2 * b 2 * b 3 - 2 * a 2 * a 3 * b 1 * b 2
      * b 3 + a 2 * b 1 ^ 2 * b 3 ^ 2 + a 2 * b 1 ^ 2 * b 3 + a 2 * b 1 * b 3 ^ 2 + a 2 * b 1 * b 3 + a 3 ^ 2 * b 1
      ^ 2 * b 2 ^ 2 + a 3 ^ 2 * b 1 ^ 2 * b 2 + a 3 ^ 2 * b 1 * b 2 ^ 2 + a 3 ^ 2 * b 1 * b 2 + a 3 * b 1 ^ 2 * b 2
      ^ 2 + a 3 * b 1 ^ 2 * b 2 + a 3 * b 1 * b 2 ^ 2 + a 3 * b 1 * b 2

def h44_g2 (a b : Fin 4 → ℝ) : ℝ := a 2 ^ 2 * b 1 ^ 2 * b 3 ^ 2 + a 2 ^ 2 * b 1 ^ 2 * b 3 + a 2 ^ 2 * b 1 * b 3 ^ 2
      + a 2 ^ 2 * b 1 * b 3 - 2 * a 2 * a 3 * b 1 ^ 2 * b 2 * b 3 - 2 * a 2 * a 3 * b 1 * b 2 * b 3 + a 2 * b 1 ^ 2
      * b 3 ^ 2 + a 2 * b 1 ^ 2 * b 3 + a 2 * b 1 * b 3 ^ 2 + a 2 * b 1 * b 3 + a 3 ^ 2 * b 1 ^ 2 * b 2 ^ 2 + a 3 ^
      2 * b 1 ^ 2 * b 2 + a 3 ^ 2 * b 1 * b 2 ^ 2 + a 3 ^ 2 * b 1 * b 2 + a 3 * b 1 ^ 2 * b 2 ^ 2 + a 3 * b 1 ^ 2 *
      b 2 + a 3 * b 1 * b 2 ^ 2 + a 3 * b 1 * b 2

def h44_R0 (t s : ℝ) (a b : Fin 4 → ℝ) : ℝ := (t + s - 1) ^ 2 * h44_g0 a b

theorem h44_L0 (a b : Fin 4 → ℝ) : h44_cw_0_0 a b * h44_cz_0_0 a b - h44_cn_0_0 a b * h44_cr_0_0 a b = h44_R0 (1 +
      a 1 + a 2 + a 3) (1 + tot b) a b := by
  simp only [h44_R0, tot, h44_g0, h44_g1, h44_g2, h44_cn_0_0, h44_cr_0_0, h44_cw_0_0, h44_cz_0_0]
  ring

def h44_R1 (t s : ℝ) (a b : Fin 4 → ℝ) : ℝ := 2 * (t + s - 1) * h44_g0 a b + (t + s - 1) ^ 2 * h44_g1 a b

theorem h44_L1 (a b : Fin 4 → ℝ) : h44_cw_0_0 a b * h44_cz_0_1 a b + h44_cw_0_1 a b * h44_cz_0_0 a b - h44_cn_0_0 a
      b * h44_cr_0_1 a b - h44_cn_0_1 a b * h44_cr_0_0 a b = h44_R1 (1 + a 1 + a 2 + a 3) (1 + tot b) a b := by
  simp only [h44_R1, tot, h44_g0, h44_g1, h44_g2, h44_cn_0_0, h44_cn_0_1, h44_cr_0_0, h44_cr_0_1, h44_cw_0_0,
      h44_cw_0_1, h44_cz_0_0, h44_cz_0_1]
  ring

def h44_R2 (t s : ℝ) (a b : Fin 4 → ℝ) : ℝ := h44_g0 a b + 2 * (t + s - 1) * h44_g1 a b + (t + s - 1) ^ 2 * h44_g2
      a b

theorem h44_L2 (a b : Fin 4 → ℝ) : h44_cw_0_0 a b * h44_cz_0_2 a b + h44_cw_0_1 a b * h44_cz_0_1 a b + h44_cw_0_2 a
      b * h44_cz_0_0 a b - h44_cn_0_0 a b * h44_cr_0_2 a b - h44_cn_0_1 a b * h44_cr_0_1 a b - h44_cn_0_2 a b *
      h44_cr_0_0 a b = h44_R2 (1 + a 1 + a 2 + a 3) (1 + tot b) a b := by
  simp only [h44_R2, tot, h44_g0, h44_g1, h44_g2, h44_cn_0_0, h44_cn_0_1, h44_cn_0_2, h44_cr_0_0, h44_cr_0_1,
      h44_cr_0_2, h44_cw_0_0, h44_cw_0_1, h44_cw_0_2, h44_cz_0_0, h44_cz_0_1, h44_cz_0_2]
  ring

def h44_R3 (t s : ℝ) (a b : Fin 4 → ℝ) : ℝ := h44_g1 a b + 2 * (t + s - 1) * h44_g2 a b

theorem h44_L3 (a b : Fin 4 → ℝ) : h44_cw_0_1 a b * h44_cz_0_2 a b + h44_cw_0_2 a b * h44_cz_0_1 a b - h44_cn_0_1 a
      b * h44_cr_0_2 a b - h44_cn_0_2 a b * h44_cr_0_1 a b = h44_R3 (1 + a 1 + a 2 + a 3) (1 + tot b) a b := by
  simp only [h44_R3, tot, h44_g0, h44_g1, h44_g2, h44_cn_0_1, h44_cn_0_2, h44_cr_0_1, h44_cr_0_2, h44_cw_0_1,
      h44_cw_0_2, h44_cz_0_1, h44_cz_0_2]
  ring

def h44_R4 (t s : ℝ) (a b : Fin 4 → ℝ) : ℝ := h44_g2 a b

theorem h44_L4 (a b : Fin 4 → ℝ) : h44_cw_0_2 a b * h44_cz_0_2 a b - h44_cn_0_2 a b * h44_cr_0_2 a b = h44_R4 (1 +
      a 1 + a 2 + a 3) (1 + tot b) a b := by
  simp only [h44_R4, tot, h44_g0, h44_g1, h44_g2, h44_cn_0_2, h44_cr_0_2, h44_cw_0_2, h44_cz_0_2]
  ring

theorem h44_R (t s : ℝ) (a b : Fin 4 → ℝ) (ht : 1 + tot a = a 0 + t) (hs : 1 + tot b = s) : coeffRight_44 a b =
    a 0 ^ 0 * h44_R0 t s a b + a 0 ^ 1 * h44_R1 t s a b + a 0 ^ 2 * h44_R2 t s a b + a 0 ^ 3 * h44_R3 t s a b + a 0
      ^ 4 * h44_R4 t s a b := by
  simp only [coeffRight_44, ht, hs, twoLeavesMonos_30, h44_R0, h44_R1, h44_R2, h44_R3, h44_R4, h44_g0, h44_g1, h44_g2, mv, mo]
  ring

theorem twoLeaves_coeff_44 (a b : Fin 4 → ℝ) : coeffLeft_44 a b = coeffRight_44 a b := by
  rw [h44_R (1 + a 1 + a 2 + a 3) (1 + tot b) a b (by simp only [tot]; ring) rfl]
  simp only [coeffLeft_44, h44_cn_0, h44_cr_0, h44_cw_0, h44_cz_0, ← h44_L0, ← h44_L1, ← h44_L2, ← h44_L3, ← h44_L4]
  ring

end Stars
