import Stars.BaseCases.TwoLeavesLists

/-!
# Two leaves: the coefficient of the monomial number 8, split by the powers of `a 0`
-/

open KGW
namespace Stars

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def h8_ca_0_0 (a b : Fin 4 → ℝ) : ℝ := a 1 ^ 2 * b 3 ^ 2 + a 1 ^ 2 * b 3 + 2 * a 1 * a 2 * b 3 ^ 2 + 2 * a 1 * a 2
      * b 3 - 2 * a 1 * a 3 * b 0 * b 3 - 2 * a 1 * a 3 * b 1 * b 3 - 2 * a 1 * a 3 * b 2 * b 3 + a 1 * b 3 ^ 2 + a
      1 * b 3 + a 2 ^ 2 * b 3 ^ 2 + a 2 ^ 2 * b 3 - 2 * a 2 * a 3 * b 0 * b 3 - 2 * a 2 * a 3 * b 1 * b 3 - 2 * a 2
      * a 3 * b 2 * b 3 + a 2 * b 3 ^ 2 + a 2 * b 3 + a 3 ^ 2 * b 0 ^ 2 + 2 * a 3 ^ 2 * b 0 * b 1 + 2 * a 3 ^ 2 * b
      0 * b 2 + a 3 ^ 2 * b 0 + a 3 ^ 2 * b 1 ^ 2 + 2 * a 3 ^ 2 * b 1 * b 2 + a 3 ^ 2 * b 1 + a 3 ^ 2 * b 2 ^ 2 + a
      3 ^ 2 * b 2 + a 3 * b 0 ^ 2 + 2 * a 3 * b 0 * b 1 + 2 * a 3 * b 0 * b 2 + a 3 * b 0 + a 3 * b 1 ^ 2 + 2 * a 3
      * b 1 * b 2 + a 3 * b 1 + a 3 * b 2 ^ 2 + a 3 * b 2

def h8_ca_0_1 (a b : Fin 4 → ℝ) : ℝ := 2 * a 1 * b 3 ^ 2 + 2 * a 1 * b 3 + 2 * a 2 * b 3 ^ 2 + 2 * a 2 * b 3 - 2 *
      a 3 * b 0 * b 3 - 2 * a 3 * b 1 * b 3 - 2 * a 3 * b 2 * b 3 + b 3 ^ 2 + b 3

def h8_ca_0_2 (a b : Fin 4 → ℝ) : ℝ := b 3 ^ 2 + b 3

theorem h8_ca_0 (a b : Fin 4 → ℝ) : ca_0 a b = a 0 ^ 0 * h8_ca_0_0 a b + a 0 ^ 1 * h8_ca_0_1 a b + a 0 ^ 2 *
      h8_ca_0_2 a b := by
  simp only [ca_0_eq, h8_ca_0_0, h8_ca_0_1, h8_ca_0_2]
  ring

def h8_cc_0_0 (a b : Fin 4 → ℝ) : ℝ := a 1 ^ 2 * b 0 ^ 2 + 2 * a 1 ^ 2 * b 0 * b 2 + 2 * a 1 ^ 2 * b 0 * b 3 + a 1
      ^ 2 * b 0 + a 1 ^ 2 * b 2 ^ 2 + 2 * a 1 ^ 2 * b 2 * b 3 + a 1 ^ 2 * b 2 + a 1 ^ 2 * b 3 ^ 2 + a 1 ^ 2 * b 3 -
      2 * a 1 * a 2 * b 0 * b 1 - 2 * a 1 * a 2 * b 1 * b 2 - 2 * a 1 * a 2 * b 1 * b 3 - 2 * a 1 * a 3 * b 0 * b 1
      - 2 * a 1 * a 3 * b 1 * b 2 - 2 * a 1 * a 3 * b 1 * b 3 + a 1 * b 0 ^ 2 + 2 * a 1 * b 0 * b 2 + 2 * a 1 * b 0
      * b 3 + a 1 * b 0 + a 1 * b 2 ^ 2 + 2 * a 1 * b 2 * b 3 + a 1 * b 2 + a 1 * b 3 ^ 2 + a 1 * b 3 + a 2 ^ 2 * b
      1 ^ 2 + a 2 ^ 2 * b 1 + 2 * a 2 * a 3 * b 1 ^ 2 + 2 * a 2 * a 3 * b 1 + a 2 * b 1 ^ 2 + a 2 * b 1 + a 3 ^ 2 *
      b 1 ^ 2 + a 3 ^ 2 * b 1 + a 3 * b 1 ^ 2 + a 3 * b 1

def h8_cc_0_1 (a b : Fin 4 → ℝ) : ℝ := - 2 * a 1 * b 0 * b 1 - 2 * a 1 * b 1 * b 2 - 2 * a 1 * b 1 * b 3 + 2 * a 2
      * b 1 ^ 2 + 2 * a 2 * b 1 + 2 * a 3 * b 1 ^ 2 + 2 * a 3 * b 1 + b 1 ^ 2 + b 1

def h8_cc_0_2 (a b : Fin 4 → ℝ) : ℝ := b 1 ^ 2 + b 1

theorem h8_cc_0 (a b : Fin 4 → ℝ) : cc_0 a b = a 0 ^ 0 * h8_cc_0_0 a b + a 0 ^ 1 * h8_cc_0_1 a b + a 0 ^ 2 *
      h8_cc_0_2 a b := by
  simp only [cc_0_eq, h8_cc_0_0, h8_cc_0_1, h8_cc_0_2]
  ring

def h8_ce_0_0 (a b : Fin 4 → ℝ) : ℝ := - a 1 ^ 2 * b 0 * b 2 + a 1 * a 2 * b 0 ^ 2 + a 1 * a 2 * b 0 * b 1 - a 1 *
      a 2 * b 0 * b 2 + a 1 * a 2 * b 0 * b 3 + a 1 * a 2 * b 0 - 2 * a 1 * a 3 * b 0 * b 2 - a 1 * b 0 * b 2 + a 2
      ^ 2 * b 0 ^ 2 + a 2 ^ 2 * b 0 * b 1 + a 2 ^ 2 * b 0 * b 3 + a 2 ^ 2 * b 0 + a 2 * a 3 * b 0 ^ 2 + a 2 * a 3 *
      b 0 * b 1 - a 2 * a 3 * b 0 * b 2 + a 2 * a 3 * b 0 * b 3 + a 2 * a 3 * b 0 + a 2 * b 0 ^ 2 + a 2 * b 0 * b 1
      + a 2 * b 0 * b 3 + a 2 * b 0 - a 3 ^ 2 * b 0 * b 2 - a 3 * b 0 * b 2

def h8_ce_0_1 (a b : Fin 4 → ℝ) : ℝ := - a 1 * b 0 * b 2 + a 1 * b 1 * b 2 + a 1 * b 2 ^ 2 + a 1 * b 2 * b 3 + a 1
      * b 2 - a 2 * b 0 * b 1 - 2 * a 2 * b 0 * b 2 - a 2 * b 0 * b 3 - a 2 * b 1 ^ 2 - a 2 * b 1 * b 2 - 2 * a 2 *
      b 1 * b 3 - a 2 * b 1 - a 2 * b 2 * b 3 - a 2 * b 3 ^ 2 - a 2 * b 3 - a 3 * b 0 * b 2 + a 3 * b 1 * b 2 + a 3
      * b 2 ^ 2 + a 3 * b 2 * b 3 + a 3 * b 2 + b 1 * b 2 + b 2 ^ 2 + b 2 * b 3 + b 2

def h8_ce_0_2 (a b : Fin 4 → ℝ) : ℝ := b 1 * b 2 + b 2 ^ 2 + b 2 * b 3 + b 2

theorem h8_ce_0 (a b : Fin 4 → ℝ) : ce_0 a b = a 0 ^ 0 * h8_ce_0_0 a b + a 0 ^ 1 * h8_ce_0_1 a b + a 0 ^ 2 *
      h8_ce_0_2 a b := by
  simp only [ce_0_eq, h8_ce_0_0, h8_ce_0_1, h8_ce_0_2]
  ring

def h8_cf_0_0 (a b : Fin 4 → ℝ) : ℝ := a 1 ^ 2 * b 0 * b 2 + a 1 ^ 2 * b 2 ^ 2 + a 1 ^ 2 * b 2 * b 3 + a 1 ^ 2 * b
      2 - a 1 * a 2 * b 0 ^ 2 - a 1 * a 2 * b 0 * b 1 - a 1 * a 2 * b 0 * b 2 - 2 * a 1 * a 2 * b 0 * b 3 - a 1 * a
      2 * b 0 - 2 * a 1 * a 2 * b 1 * b 2 - a 1 * a 2 * b 1 * b 3 - a 1 * a 2 * b 2 * b 3 - a 1 * a 2 * b 3 ^ 2 - a
      1 * a 2 * b 3 + a 1 * a 3 * b 0 * b 2 - a 1 * a 3 * b 1 * b 2 + a 1 * a 3 * b 2 ^ 2 + a 1 * a 3 * b 2 * b 3 +
      a 1 * a 3 * b 2 + a 1 * b 0 * b 2 + a 1 * b 2 ^ 2 + a 1 * b 2 * b 3 + a 1 * b 2 + a 2 ^ 2 * b 0 * b 1 + a 2 ^
      2 * b 1 ^ 2 + a 2 ^ 2 * b 1 * b 3 + a 2 ^ 2 * b 1 + a 2 * a 3 * b 0 * b 1 + a 2 * a 3 * b 1 ^ 2 - a 2 * a 3 *
      b 1 * b 2 + a 2 * a 3 * b 1 * b 3 + a 2 * a 3 * b 1 + a 2 * b 0 * b 1 + a 2 * b 1 ^ 2 + a 2 * b 1 * b 3 + a 2
      * b 1 - a 3 ^ 2 * b 1 * b 2 - a 3 * b 1 * b 2

def h8_cf_0_1 (a b : Fin 4 → ℝ) : ℝ := a 1 * b 0 * b 2 - a 1 * b 1 * b 2 + a 1 * b 2 ^ 2 + a 1 * b 2 * b 3 + a 1 *
      b 2 + a 2 * b 0 * b 1 + a 2 * b 1 ^ 2 - a 2 * b 1 * b 2 + a 2 * b 1 * b 3 + a 2 * b 1 - 2 * a 3 * b 1 * b 2 -
      b 1 * b 2

def h8_cf_0_2 (a b : Fin 4 → ℝ) : ℝ := - b 1 * b 2

theorem h8_cf_0 (a b : Fin 4 → ℝ) : cf_0 a b = a 0 ^ 0 * h8_cf_0_0 a b + a 0 ^ 1 * h8_cf_0_1 a b + a 0 ^ 2 *
      h8_cf_0_2 a b := by
  simp only [cf_0_eq, h8_cf_0_0, h8_cf_0_1, h8_cf_0_2]
  ring

def h8_cg_0_0 (a b : Fin 4 → ℝ) : ℝ := - a 1 ^ 2 * b 0 * b 3 - 2 * a 1 * a 2 * b 0 * b 3 + a 1 * a 3 * b 0 ^ 2 + a
      1 * a 3 * b 0 * b 1 + a 1 * a 3 * b 0 * b 2 - a 1 * a 3 * b 0 * b 3 + a 1 * a 3 * b 0 - a 1 * b 0 * b 3 - a 2
      ^ 2 * b 0 * b 3 + a 2 * a 3 * b 0 ^ 2 + a 2 * a 3 * b 0 * b 1 + a 2 * a 3 * b 0 * b 2 - a 2 * a 3 * b 0 * b 3
      + a 2 * a 3 * b 0 - a 2 * b 0 * b 3 + a 3 ^ 2 * b 0 ^ 2 + a 3 ^ 2 * b 0 * b 1 + a 3 ^ 2 * b 0 * b 2 + a 3 ^ 2
      * b 0 + a 3 * b 0 ^ 2 + a 3 * b 0 * b 1 + a 3 * b 0 * b 2 + a 3 * b 0

def h8_cg_0_1 (a b : Fin 4 → ℝ) : ℝ := - a 1 * b 0 * b 3 + a 1 * b 1 * b 3 + a 1 * b 2 * b 3 + a 1 * b 3 ^ 2 + a 1
      * b 3 - a 2 * b 0 * b 3 + a 2 * b 1 * b 3 + a 2 * b 2 * b 3 + a 2 * b 3 ^ 2 + a 2 * b 3 - a 3 * b 0 * b 1 - a
      3 * b 0 * b 2 - 2 * a 3 * b 0 * b 3 - a 3 * b 1 ^ 2 - 2 * a 3 * b 1 * b 2 - a 3 * b 1 * b 3 - a 3 * b 1 - a 3
      * b 2 ^ 2 - a 3 * b 2 * b 3 - a 3 * b 2 + b 1 * b 3 + b 2 * b 3 + b 3 ^ 2 + b 3

def h8_cg_0_2 (a b : Fin 4 → ℝ) : ℝ := b 1 * b 3 + b 2 * b 3 + b 3 ^ 2 + b 3

theorem h8_cg_0 (a b : Fin 4 → ℝ) : cg_0 a b = a 0 ^ 0 * h8_cg_0_0 a b + a 0 ^ 1 * h8_cg_0_1 a b + a 0 ^ 2 *
      h8_cg_0_2 a b := by
  simp only [cg_0_eq, h8_cg_0_0, h8_cg_0_1, h8_cg_0_2]
  ring

def h8_ch_0_0 (a b : Fin 4 → ℝ) : ℝ := a 1 ^ 2 * b 0 * b 3 + a 1 ^ 2 * b 2 * b 3 + a 1 ^ 2 * b 3 ^ 2 + a 1 ^ 2 * b
      3 + a 1 * a 2 * b 0 * b 3 - a 1 * a 2 * b 1 * b 3 + a 1 * a 2 * b 2 * b 3 + a 1 * a 2 * b 3 ^ 2 + a 1 * a 2 *
      b 3 - a 1 * a 3 * b 0 ^ 2 - a 1 * a 3 * b 0 * b 1 - 2 * a 1 * a 3 * b 0 * b 2 - a 1 * a 3 * b 0 * b 3 - a 1 *
      a 3 * b 0 - a 1 * a 3 * b 1 * b 2 - 2 * a 1 * a 3 * b 1 * b 3 - a 1 * a 3 * b 2 ^ 2 - a 1 * a 3 * b 2 * b 3 -
      a 1 * a 3 * b 2 + a 1 * b 0 * b 3 + a 1 * b 2 * b 3 + a 1 * b 3 ^ 2 + a 1 * b 3 - a 2 ^ 2 * b 1 * b 3 + a 2 *
      a 3 * b 0 * b 1 + a 2 * a 3 * b 1 ^ 2 + a 2 * a 3 * b 1 * b 2 - a 2 * a 3 * b 1 * b 3 + a 2 * a 3 * b 1 - a 2
      * b 1 * b 3 + a 3 ^ 2 * b 0 * b 1 + a 3 ^ 2 * b 1 ^ 2 + a 3 ^ 2 * b 1 * b 2 + a 3 ^ 2 * b 1 + a 3 * b 0 * b 1
      + a 3 * b 1 ^ 2 + a 3 * b 1 * b 2 + a 3 * b 1

def h8_ch_0_1 (a b : Fin 4 → ℝ) : ℝ := a 1 * b 0 * b 3 - a 1 * b 1 * b 3 + a 1 * b 2 * b 3 + a 1 * b 3 ^ 2 + a 1 *
      b 3 - 2 * a 2 * b 1 * b 3 + a 3 * b 0 * b 1 + a 3 * b 1 ^ 2 + a 3 * b 1 * b 2 - a 3 * b 1 * b 3 + a 3 * b 1 -
      b 1 * b 3

def h8_ch_0_2 (a b : Fin 4 → ℝ) : ℝ := - b 1 * b 3

theorem h8_ch_0 (a b : Fin 4 → ℝ) : ch_0 a b = a 0 ^ 0 * h8_ch_0_0 a b + a 0 ^ 1 * h8_ch_0_1 a b + a 0 ^ 2 *
      h8_ch_0_2 a b := by
  simp only [ch_0_eq, h8_ch_0_0, h8_ch_0_1, h8_ch_0_2]
  ring

def h8_cn_0_0 (a b : Fin 4 → ℝ) : ℝ := a 1 ^ 2 * b 2 ^ 2 + 2 * a 1 ^ 2 * b 2 * b 3 + a 1 ^ 2 * b 2 + a 1 ^ 2 * b 3
      ^ 2 + a 1 ^ 2 * b 3 - 2 * a 1 * a 2 * b 0 * b 2 - 2 * a 1 * a 2 * b 0 * b 3 - 2 * a 1 * a 2 * b 1 * b 2 - 2 *
      a 1 * a 2 * b 1 * b 3 - 2 * a 1 * a 3 * b 0 * b 2 - 2 * a 1 * a 3 * b 0 * b 3 - 2 * a 1 * a 3 * b 1 * b 2 - 2
      * a 1 * a 3 * b 1 * b 3 + a 1 * b 2 ^ 2 + 2 * a 1 * b 2 * b 3 + a 1 * b 2 + a 1 * b 3 ^ 2 + a 1 * b 3 + a 2 ^
      2 * b 0 ^ 2 + 2 * a 2 ^ 2 * b 0 * b 1 + a 2 ^ 2 * b 0 + a 2 ^ 2 * b 1 ^ 2 + a 2 ^ 2 * b 1 + 2 * a 2 * a 3 * b
      0 ^ 2 + 4 * a 2 * a 3 * b 0 * b 1 + 2 * a 2 * a 3 * b 0 + 2 * a 2 * a 3 * b 1 ^ 2 + 2 * a 2 * a 3 * b 1 + a 2
      * b 0 ^ 2 + 2 * a 2 * b 0 * b 1 + a 2 * b 0 + a 2 * b 1 ^ 2 + a 2 * b 1 + a 3 ^ 2 * b 0 ^ 2 + 2 * a 3 ^ 2 * b
      0 * b 1 + a 3 ^ 2 * b 0 + a 3 ^ 2 * b 1 ^ 2 + a 3 ^ 2 * b 1 + a 3 * b 0 ^ 2 + 2 * a 3 * b 0 * b 1 + a 3 * b 0
      + a 3 * b 1 ^ 2 + a 3 * b 1

def h8_cn_0_1 (a b : Fin 4 → ℝ) : ℝ := 2 * a 1 * b 2 ^ 2 + 4 * a 1 * b 2 * b 3 + 2 * a 1 * b 2 + 2 * a 1 * b 3 ^ 2
      + 2 * a 1 * b 3 - 2 * a 2 * b 0 * b 2 - 2 * a 2 * b 0 * b 3 - 2 * a 2 * b 1 * b 2 - 2 * a 2 * b 1 * b 3 - 2 *
      a 3 * b 0 * b 2 - 2 * a 3 * b 0 * b 3 - 2 * a 3 * b 1 * b 2 - 2 * a 3 * b 1 * b 3 + b 2 ^ 2 + 2 * b 2 * b 3 +
      b 2 + b 3 ^ 2 + b 3

def h8_cn_0_2 (a b : Fin 4 → ℝ) : ℝ := b 2 ^ 2 + 2 * b 2 * b 3 + b 2 + b 3 ^ 2 + b 3

theorem h8_cn_0 (a b : Fin 4 → ℝ) : cn_0 a b = a 0 ^ 0 * h8_cn_0_0 a b + a 0 ^ 1 * h8_cn_0_1 a b + a 0 ^ 2 *
      h8_cn_0_2 a b := by
  simp only [cn_0_eq, h8_cn_0_0, h8_cn_0_1, h8_cn_0_2]
  ring

def h8_cp_0_0 (a b : Fin 4 → ℝ) : ℝ := a 1 ^ 2 * b 0 ^ 2 + a 1 ^ 2 * b 0 * b 2 + a 1 ^ 2 * b 0 * b 3 + a 1 ^ 2 * b
      0 + a 1 * a 2 * b 0 ^ 2 - a 1 * a 2 * b 0 * b 1 + a 1 * a 2 * b 0 * b 2 + a 1 * a 2 * b 0 * b 3 + a 1 * a 2 *
      b 0 + a 1 * a 3 * b 0 ^ 2 - a 1 * a 3 * b 0 * b 1 + a 1 * a 3 * b 0 * b 2 + a 1 * a 3 * b 0 * b 3 + a 1 * a 3
      * b 0 + a 1 * b 0 ^ 2 + a 1 * b 0 * b 2 + a 1 * b 0 * b 3 + a 1 * b 0 - a 2 ^ 2 * b 0 * b 1 - 2 * a 2 * a 3 *
      b 0 * b 1 - a 2 * b 0 * b 1 - a 3 ^ 2 * b 0 * b 1 - a 3 * b 0 * b 1

def h8_cp_0_1 (a b : Fin 4 → ℝ) : ℝ := - 2 * a 1 * b 0 * b 1 - a 1 * b 0 * b 2 - a 1 * b 0 * b 3 - a 1 * b 1 * b 2
      - a 1 * b 1 * b 3 - a 1 * b 2 ^ 2 - 2 * a 1 * b 2 * b 3 - a 1 * b 2 - a 1 * b 3 ^ 2 - a 1 * b 3 - a 2 * b 0 *
      b 1 + a 2 * b 1 ^ 2 + a 2 * b 1 * b 2 + a 2 * b 1 * b 3 + a 2 * b 1 - a 3 * b 0 * b 1 + a 3 * b 1 ^ 2 + a 3 *
      b 1 * b 2 + a 3 * b 1 * b 3 + a 3 * b 1 + b 1 ^ 2 + b 1 * b 2 + b 1 * b 3 + b 1

def h8_cp_0_2 (a b : Fin 4 → ℝ) : ℝ := b 1 ^ 2 + b 1 * b 2 + b 1 * b 3 + b 1

theorem h8_cp_0 (a b : Fin 4 → ℝ) : cp_0 a b = a 0 ^ 0 * h8_cp_0_0 a b + a 0 ^ 1 * h8_cp_0_1 a b + a 0 ^ 2 *
      h8_cp_0_2 a b := by
  simp only [cp_0_eq, h8_cp_0_0, h8_cp_0_1, h8_cp_0_2]
  ring

def h8_cq_0_0 (a b : Fin 4 → ℝ) : ℝ := - a 1 ^ 2 * b 2 * b 3 + a 1 * a 2 * b 0 * b 3 + a 1 * a 2 * b 1 * b 3 - a 1
      * a 2 * b 2 * b 3 + a 1 * a 2 * b 3 ^ 2 + a 1 * a 2 * b 3 + a 1 * a 3 * b 0 * b 2 + a 1 * a 3 * b 1 * b 2 + a
      1 * a 3 * b 2 ^ 2 - a 1 * a 3 * b 2 * b 3 + a 1 * a 3 * b 2 - a 1 * b 2 * b 3 + a 2 ^ 2 * b 0 * b 3 + a 2 ^ 2
      * b 1 * b 3 + a 2 ^ 2 * b 3 ^ 2 + a 2 ^ 2 * b 3 - a 2 * a 3 * b 0 ^ 2 - 2 * a 2 * a 3 * b 0 * b 1 - a 2 * a 3
      * b 0 * b 2 - a 2 * a 3 * b 0 * b 3 - a 2 * a 3 * b 0 - a 2 * a 3 * b 1 ^ 2 - a 2 * a 3 * b 1 * b 2 - a 2 * a
      3 * b 1 * b 3 - a 2 * a 3 * b 1 - 2 * a 2 * a 3 * b 2 * b 3 + a 2 * b 0 * b 3 + a 2 * b 1 * b 3 + a 2 * b 3 ^
      2 + a 2 * b 3 + a 3 ^ 2 * b 0 * b 2 + a 3 ^ 2 * b 1 * b 2 + a 3 ^ 2 * b 2 ^ 2 + a 3 ^ 2 * b 2 + a 3 * b 0 * b
      2 + a 3 * b 1 * b 2 + a 3 * b 2 ^ 2 + a 3 * b 2

def h8_cq_0_1 (a b : Fin 4 → ℝ) : ℝ := - 2 * a 1 * b 2 * b 3 + a 2 * b 0 * b 3 + a 2 * b 1 * b 3 - a 2 * b 2 * b 3
      + a 2 * b 3 ^ 2 + a 2 * b 3 + a 3 * b 0 * b 2 + a 3 * b 1 * b 2 + a 3 * b 2 ^ 2 - a 3 * b 2 * b 3 + a 3 * b 2
      - b 2 * b 3

def h8_cq_0_2 (a b : Fin 4 → ℝ) : ℝ := - b 2 * b 3

theorem h8_cq_0 (a b : Fin 4 → ℝ) : cq_0 a b = a 0 ^ 0 * h8_cq_0_0 a b + a 0 ^ 1 * h8_cq_0_1 a b + a 0 ^ 2 *
      h8_cq_0_2 a b := by
  simp only [cq_0_eq, h8_cq_0_0, h8_cq_0_1, h8_cq_0_2]
  ring

def h8_cs_0_0 (a b : Fin 4 → ℝ) : ℝ := a 1 ^ 2 * a 2 * b 3 ^ 2 + a 1 ^ 2 * a 2 * b 3 + a 1 ^ 2 * a 3 * b 0 ^ 2 + 2
      * a 1 ^ 2 * a 3 * b 0 * b 2 + a 1 ^ 2 * a 3 * b 0 + a 1 ^ 2 * a 3 * b 2 ^ 2 + a 1 ^ 2 * a 3 * b 2 + a 1 ^ 2 *
      b 0 ^ 2 * b 3 + 2 * a 1 ^ 2 * b 0 * b 2 * b 3 + a 1 ^ 2 * b 0 * b 3 ^ 2 + a 1 ^ 2 * b 0 * b 3 + a 1 ^ 2 * b 2
      ^ 2 * b 3 + a 1 ^ 2 * b 2 * b 3 ^ 2 + a 1 ^ 2 * b 2 * b 3 + a 1 * a 2 ^ 2 * b 3 ^ 2 + a 1 * a 2 ^ 2 * b 3 - 2
      * a 1 * a 2 * a 3 * b 0 * b 1 - 2 * a 1 * a 2 * a 3 * b 0 * b 3 - 2 * a 1 * a 2 * a 3 * b 1 * b 2 - 2 * a 1 *
      a 2 * a 3 * b 1 * b 3 - 2 * a 1 * a 2 * a 3 * b 2 * b 3 - 2 * a 1 * a 2 * b 0 * b 1 * b 3 + a 1 * a 2 * b 0 *
      b 3 - 2 * a 1 * a 2 * b 1 * b 2 * b 3 + a 1 * a 2 * b 1 * b 3 + a 1 * a 2 * b 2 * b 3 + a 1 * a 2 * b 3 ^ 2 +
      a 1 * a 2 * b 3 + a 1 * a 3 ^ 2 * b 0 ^ 2 + 2 * a 1 * a 3 ^ 2 * b 0 * b 2 + a 1 * a 3 ^ 2 * b 0 + a 1 * a 3 ^
      2 * b 2 ^ 2 + a 1 * a 3 ^ 2 * b 2 + a 1 * a 3 * b 0 ^ 2 - 2 * a 1 * a 3 * b 0 * b 1 * b 3 + a 1 * a 3 * b 0 *
      b 1 + 2 * a 1 * a 3 * b 0 * b 2 + a 1 * a 3 * b 0 * b 3 + a 1 * a 3 * b 0 - 2 * a 1 * a 3 * b 1 * b 2 * b 3 +
      a 1 * a 3 * b 1 * b 2 + a 1 * a 3 * b 2 ^ 2 + a 1 * a 3 * b 2 * b 3 + a 1 * a 3 * b 2 + a 1 * b 0 ^ 2 * b 3 +
      2 * a 1 * b 0 * b 2 * b 3 + a 1 * b 0 * b 3 ^ 2 + a 1 * b 0 * b 3 + a 1 * b 2 ^ 2 * b 3 + a 1 * b 2 * b 3 ^ 2
      + a 1 * b 2 * b 3 + a 2 ^ 2 * a 3 * b 1 ^ 2 + a 2 ^ 2 * a 3 * b 1 + a 2 ^ 2 * b 1 ^ 2 * b 3 + a 2 ^ 2 * b 1 *
      b 3 ^ 2 + a 2 ^ 2 * b 1 * b 3 + a 2 * a 3 ^ 2 * b 1 ^ 2 + a 2 * a 3 ^ 2 * b 1 - 2 * a 2 * a 3 * b 0 * b 1 * b
      3 + a 2 * a 3 * b 0 * b 1 + a 2 * a 3 * b 1 ^ 2 - 2 * a 2 * a 3 * b 1 * b 2 * b 3 + a 2 * a 3 * b 1 * b 2 + a
      2 * a 3 * b 1 * b 3 + a 2 * a 3 * b 1 + a 2 * b 1 ^ 2 * b 3 + a 2 * b 1 * b 3 ^ 2 + a 2 * b 1 * b 3 + a 3 ^ 2
      * b 0 ^ 2 * b 1 + a 3 ^ 2 * b 0 * b 1 ^ 2 + 2 * a 3 ^ 2 * b 0 * b 1 * b 2 + a 3 ^ 2 * b 0 * b 1 + a 3 ^ 2 * b
      1 ^ 2 * b 2 + a 3 ^ 2 * b 1 * b 2 ^ 2 + a 3 ^ 2 * b 1 * b 2 + a 3 * b 0 ^ 2 * b 1 + a 3 * b 0 * b 1 ^ 2 + 2 *
      a 3 * b 0 * b 1 * b 2 + a 3 * b 0 * b 1 + a 3 * b 1 ^ 2 * b 2 + a 3 * b 1 * b 2 ^ 2 + a 3 * b 1 * b 2

def h8_cs_0_1 (a b : Fin 4 → ℝ) : ℝ := a 1 ^ 2 * b 3 ^ 2 + a 1 ^ 2 * b 3 + 2 * a 1 * a 2 * b 3 ^ 2 + 2 * a 1 * a 2
      * b 3 - 2 * a 1 * a 3 * b 0 * b 1 - 2 * a 1 * a 3 * b 0 * b 3 - 2 * a 1 * a 3 * b 1 * b 2 - 2 * a 1 * a 3 * b
      1 * b 3 - 2 * a 1 * a 3 * b 2 * b 3 - 2 * a 1 * b 0 * b 1 * b 3 + a 1 * b 0 * b 3 - 2 * a 1 * b 1 * b 2 * b 3
      + a 1 * b 1 * b 3 + a 1 * b 2 * b 3 + a 1 * b 3 ^ 2 + a 1 * b 3 + 2 * a 2 * a 3 * b 1 ^ 2 + 2 * a 2 * a 3 * b
      1 + 2 * a 2 * b 1 ^ 2 * b 3 + 2 * a 2 * b 1 * b 3 ^ 2 + 2 * a 2 * b 1 * b 3 + a 3 ^ 2 * b 1 ^ 2 + a 3 ^ 2 * b
      1 - 2 * a 3 * b 0 * b 1 * b 3 + a 3 * b 0 * b 1 + a 3 * b 1 ^ 2 - 2 * a 3 * b 1 * b 2 * b 3 + a 3 * b 1 * b 2
      + a 3 * b 1 * b 3 + a 3 * b 1 + b 1 ^ 2 * b 3 + b 1 * b 3 ^ 2 + b 1 * b 3

def h8_cs_0_2 (a b : Fin 4 → ℝ) : ℝ := a 1 * b 3 ^ 2 + a 1 * b 3 + a 3 * b 1 ^ 2 + a 3 * b 1 + b 1 ^ 2 * b 3 + b 1
      * b 3 ^ 2 + b 1 * b 3

theorem h8_cs_0 (a b : Fin 4 → ℝ) : cs_0 a b = a 0 ^ 0 * h8_cs_0_0 a b + a 0 ^ 1 * h8_cs_0_1 a b + a 0 ^ 2 *
      h8_cs_0_2 a b := by
  simp only [cs_0_eq, h8_cs_0_0, h8_cs_0_1, h8_cs_0_2]
  ring

def h8_cx_0_0 (a b : Fin 4 → ℝ) : ℝ := a 1 ^ 2 * a 2 * b 0 ^ 2 + a 1 ^ 2 * a 2 * b 0 + a 1 ^ 2 * a 3 * b 0 ^ 2 + a
      1 ^ 2 * a 3 * b 0 + a 1 ^ 2 * b 0 ^ 2 * b 2 + a 1 ^ 2 * b 0 ^ 2 * b 3 + a 1 ^ 2 * b 0 * b 2 ^ 2 + 2 * a 1 ^ 2
      * b 0 * b 2 * b 3 + a 1 ^ 2 * b 0 * b 2 + a 1 ^ 2 * b 0 * b 3 ^ 2 + a 1 ^ 2 * b 0 * b 3 + a 1 * a 2 ^ 2 * b 0
      ^ 2 + a 1 * a 2 ^ 2 * b 0 + 2 * a 1 * a 2 * a 3 * b 0 ^ 2 + 2 * a 1 * a 2 * a 3 * b 0 + a 1 * a 2 * b 0 ^ 2 -
      2 * a 1 * a 2 * b 0 * b 1 * b 2 - 2 * a 1 * a 2 * b 0 * b 1 * b 3 + a 1 * a 2 * b 0 * b 1 + a 1 * a 2 * b 0 *
      b 2 + a 1 * a 2 * b 0 * b 3 + a 1 * a 2 * b 0 + a 1 * a 3 ^ 2 * b 0 ^ 2 + a 1 * a 3 ^ 2 * b 0 + a 1 * a 3 * b
      0 ^ 2 - 2 * a 1 * a 3 * b 0 * b 1 * b 2 - 2 * a 1 * a 3 * b 0 * b 1 * b 3 + a 1 * a 3 * b 0 * b 1 + a 1 * a 3
      * b 0 * b 2 + a 1 * a 3 * b 0 * b 3 + a 1 * a 3 * b 0 + a 1 * b 0 ^ 2 * b 2 + a 1 * b 0 ^ 2 * b 3 + a 1 * b 0
      * b 2 ^ 2 + 2 * a 1 * b 0 * b 2 * b 3 + a 1 * b 0 * b 2 + a 1 * b 0 * b 3 ^ 2 + a 1 * b 0 * b 3 + a 2 ^ 2 * b
      0 ^ 2 * b 1 + a 2 ^ 2 * b 0 * b 1 ^ 2 + a 2 ^ 2 * b 0 * b 1 + 2 * a 2 * a 3 * b 0 ^ 2 * b 1 + 2 * a 2 * a 3 *
      b 0 * b 1 ^ 2 + 2 * a 2 * a 3 * b 0 * b 1 + a 2 * b 0 ^ 2 * b 1 + a 2 * b 0 * b 1 ^ 2 + a 2 * b 0 * b 1 + a 3
      ^ 2 * b 0 ^ 2 * b 1 + a 3 ^ 2 * b 0 * b 1 ^ 2 + a 3 ^ 2 * b 0 * b 1 + a 3 * b 0 ^ 2 * b 1 + a 3 * b 0 * b 1 ^
      2 + a 3 * b 0 * b 1

def h8_cx_0_1 (a b : Fin 4 → ℝ) : ℝ := a 1 ^ 2 * b 2 ^ 2 + 2 * a 1 ^ 2 * b 2 * b 3 + a 1 ^ 2 * b 2 + a 1 ^ 2 * b 3
      ^ 2 + a 1 ^ 2 * b 3 - 2 * a 1 * a 2 * b 0 * b 1 - 2 * a 1 * a 2 * b 0 * b 2 - 2 * a 1 * a 2 * b 0 * b 3 - 2 *
      a 1 * a 2 * b 1 * b 2 - 2 * a 1 * a 2 * b 1 * b 3 - 2 * a 1 * a 3 * b 0 * b 1 - 2 * a 1 * a 3 * b 0 * b 2 - 2
      * a 1 * a 3 * b 0 * b 3 - 2 * a 1 * a 3 * b 1 * b 2 - 2 * a 1 * a 3 * b 1 * b 3 - 2 * a 1 * b 0 * b 1 * b 2 -
      2 * a 1 * b 0 * b 1 * b 3 + a 1 * b 0 * b 2 + a 1 * b 0 * b 3 + a 1 * b 1 * b 2 + a 1 * b 1 * b 3 + a 1 * b 2
      ^ 2 + 2 * a 1 * b 2 * b 3 + a 1 * b 2 + a 1 * b 3 ^ 2 + a 1 * b 3 + a 2 ^ 2 * b 1 ^ 2 + a 2 ^ 2 * b 1 + 2 * a
      2 * a 3 * b 1 ^ 2 + 2 * a 2 * a 3 * b 1 - 2 * a 2 * b 0 * b 1 * b 2 - 2 * a 2 * b 0 * b 1 * b 3 + a 2 * b 0 *
      b 1 + a 2 * b 1 ^ 2 + a 2 * b 1 * b 2 + a 2 * b 1 * b 3 + a 2 * b 1 + a 3 ^ 2 * b 1 ^ 2 + a 3 ^ 2 * b 1 - 2 *
      a 3 * b 0 * b 1 * b 2 - 2 * a 3 * b 0 * b 1 * b 3 + a 3 * b 0 * b 1 + a 3 * b 1 ^ 2 + a 3 * b 1 * b 2 + a 3 *
      b 1 * b 3 + a 3 * b 1 + b 1 ^ 2 * b 2 + b 1 ^ 2 * b 3 + b 1 * b 2 ^ 2 + 2 * b 1 * b 2 * b 3 + b 1 * b 2 + b 1
      * b 3 ^ 2 + b 1 * b 3

def h8_cx_0_2 (a b : Fin 4 → ℝ) : ℝ := a 1 * b 2 ^ 2 + 2 * a 1 * b 2 * b 3 + a 1 * b 2 + a 1 * b 3 ^ 2 + a 1 * b 3
      + a 2 * b 1 ^ 2 + a 2 * b 1 + a 3 * b 1 ^ 2 + a 3 * b 1 + b 1 ^ 2 * b 2 + b 1 ^ 2 * b 3 + b 1 * b 2 ^ 2 + 2 *
      b 1 * b 2 * b 3 + b 1 * b 2 + b 1 * b 3 ^ 2 + b 1 * b 3

theorem h8_cx_0 (a b : Fin 4 → ℝ) : cx_0 a b = a 0 ^ 0 * h8_cx_0_0 a b + a 0 ^ 1 * h8_cx_0_1 a b + a 0 ^ 2 *
      h8_cx_0_2 a b := by
  simp only [cx_0_eq, h8_cx_0_0, h8_cx_0_1, h8_cx_0_2]
  ring

def h8_cy_0_0 (a b : Fin 4 → ℝ) : ℝ := a 1 ^ 2 * a 2 * b 3 ^ 2 + a 1 ^ 2 * a 2 * b 3 + a 1 ^ 2 * a 3 * b 2 ^ 2 + a
      1 ^ 2 * a 3 * b 2 + a 1 ^ 2 * b 2 ^ 2 * b 3 + a 1 ^ 2 * b 2 * b 3 ^ 2 + a 1 ^ 2 * b 2 * b 3 + a 1 * a 2 ^ 2 *
      b 3 ^ 2 + a 1 * a 2 ^ 2 * b 3 - 2 * a 1 * a 2 * a 3 * b 0 * b 2 - 2 * a 1 * a 2 * a 3 * b 0 * b 3 - 2 * a 1 *
      a 2 * a 3 * b 1 * b 2 - 2 * a 1 * a 2 * a 3 * b 1 * b 3 - 2 * a 1 * a 2 * a 3 * b 2 * b 3 - 2 * a 1 * a 2 * b
      0 * b 2 * b 3 + a 1 * a 2 * b 0 * b 3 - 2 * a 1 * a 2 * b 1 * b 2 * b 3 + a 1 * a 2 * b 1 * b 3 + a 1 * a 2 *
      b 2 * b 3 + a 1 * a 2 * b 3 ^ 2 + a 1 * a 2 * b 3 + a 1 * a 3 ^ 2 * b 2 ^ 2 + a 1 * a 3 ^ 2 * b 2 - 2 * a 1 *
      a 3 * b 0 * b 2 * b 3 + a 1 * a 3 * b 0 * b 2 - 2 * a 1 * a 3 * b 1 * b 2 * b 3 + a 1 * a 3 * b 1 * b 2 + a 1
      * a 3 * b 2 ^ 2 + a 1 * a 3 * b 2 * b 3 + a 1 * a 3 * b 2 + a 1 * b 2 ^ 2 * b 3 + a 1 * b 2 * b 3 ^ 2 + a 1 *
      b 2 * b 3 + a 2 ^ 2 * a 3 * b 0 ^ 2 + 2 * a 2 ^ 2 * a 3 * b 0 * b 1 + a 2 ^ 2 * a 3 * b 0 + a 2 ^ 2 * a 3 * b
      1 ^ 2 + a 2 ^ 2 * a 3 * b 1 + a 2 ^ 2 * b 0 ^ 2 * b 3 + 2 * a 2 ^ 2 * b 0 * b 1 * b 3 + a 2 ^ 2 * b 0 * b 3 ^
      2 + a 2 ^ 2 * b 0 * b 3 + a 2 ^ 2 * b 1 ^ 2 * b 3 + a 2 ^ 2 * b 1 * b 3 ^ 2 + a 2 ^ 2 * b 1 * b 3 + a 2 * a 3
      ^ 2 * b 0 ^ 2 + 2 * a 2 * a 3 ^ 2 * b 0 * b 1 + a 2 * a 3 ^ 2 * b 0 + a 2 * a 3 ^ 2 * b 1 ^ 2 + a 2 * a 3 ^ 2
      * b 1 + a 2 * a 3 * b 0 ^ 2 + 2 * a 2 * a 3 * b 0 * b 1 - 2 * a 2 * a 3 * b 0 * b 2 * b 3 + a 2 * a 3 * b 0 *
      b 2 + a 2 * a 3 * b 0 * b 3 + a 2 * a 3 * b 0 + a 2 * a 3 * b 1 ^ 2 - 2 * a 2 * a 3 * b 1 * b 2 * b 3 + a 2 *
      a 3 * b 1 * b 2 + a 2 * a 3 * b 1 * b 3 + a 2 * a 3 * b 1 + a 2 * b 0 ^ 2 * b 3 + 2 * a 2 * b 0 * b 1 * b 3 +
      a 2 * b 0 * b 3 ^ 2 + a 2 * b 0 * b 3 + a 2 * b 1 ^ 2 * b 3 + a 2 * b 1 * b 3 ^ 2 + a 2 * b 1 * b 3 + a 3 ^ 2
      * b 0 ^ 2 * b 2 + 2 * a 3 ^ 2 * b 0 * b 1 * b 2 + a 3 ^ 2 * b 0 * b 2 ^ 2 + a 3 ^ 2 * b 0 * b 2 + a 3 ^ 2 * b
      1 ^ 2 * b 2 + a 3 ^ 2 * b 1 * b 2 ^ 2 + a 3 ^ 2 * b 1 * b 2 + a 3 * b 0 ^ 2 * b 2 + 2 * a 3 * b 0 * b 1 * b 2
      + a 3 * b 0 * b 2 ^ 2 + a 3 * b 0 * b 2 + a 3 * b 1 ^ 2 * b 2 + a 3 * b 1 * b 2 ^ 2 + a 3 * b 1 * b 2

def h8_cy_0_1 (a b : Fin 4 → ℝ) : ℝ := 2 * a 1 * a 2 * b 3 ^ 2 + 2 * a 1 * a 2 * b 3 + 2 * a 1 * a 3 * b 2 ^ 2 + 2
      * a 1 * a 3 * b 2 + 2 * a 1 * b 2 ^ 2 * b 3 + 2 * a 1 * b 2 * b 3 ^ 2 + 2 * a 1 * b 2 * b 3 + a 2 ^ 2 * b 3 ^
      2 + a 2 ^ 2 * b 3 - 2 * a 2 * a 3 * b 0 * b 2 - 2 * a 2 * a 3 * b 0 * b 3 - 2 * a 2 * a 3 * b 1 * b 2 - 2 * a
      2 * a 3 * b 1 * b 3 - 2 * a 2 * a 3 * b 2 * b 3 - 2 * a 2 * b 0 * b 2 * b 3 + a 2 * b 0 * b 3 - 2 * a 2 * b 1
      * b 2 * b 3 + a 2 * b 1 * b 3 + a 2 * b 2 * b 3 + a 2 * b 3 ^ 2 + a 2 * b 3 + a 3 ^ 2 * b 2 ^ 2 + a 3 ^ 2 * b
      2 - 2 * a 3 * b 0 * b 2 * b 3 + a 3 * b 0 * b 2 - 2 * a 3 * b 1 * b 2 * b 3 + a 3 * b 1 * b 2 + a 3 * b 2 ^ 2
      + a 3 * b 2 * b 3 + a 3 * b 2 + b 2 ^ 2 * b 3 + b 2 * b 3 ^ 2 + b 2 * b 3

def h8_cy_0_2 (a b : Fin 4 → ℝ) : ℝ := a 2 * b 3 ^ 2 + a 2 * b 3 + a 3 * b 2 ^ 2 + a 3 * b 2 + b 2 ^ 2 * b 3 + b 2
      * b 3 ^ 2 + b 2 * b 3

theorem h8_cy_0 (a b : Fin 4 → ℝ) : cy_0 a b = a 0 ^ 0 * h8_cy_0_0 a b + a 0 ^ 1 * h8_cy_0_1 a b + a 0 ^ 2 *
      h8_cy_0_2 a b := by
  simp only [cy_0_eq, h8_cy_0_0, h8_cy_0_1, h8_cy_0_2]
  ring

def h8_R0 (t s : ℝ) (a b : Fin 4 → ℝ) : ℝ := - 2 * t ^ 3 * a 1 * a 2 * b 0 * b 1 * b 3 ^ 2 - 2 * t ^ 3 * a 1 * a 2
      * b 0 * b 1 * b 3 + 2 * t ^ 3 * a 1 * a 3 * b 0 * b 1 * b 2 * b 3 + 2 * t ^ 2 * s * a 1 ^ 2 * a 2 * b 0 * b 3
      ^ 2 + 2 * t ^ 2 * s * a 1 ^ 2 * a 2 * b 0 * b 3 - 2 * t ^ 2 * s * a 1 ^ 2 * a 3 * b 0 * b 2 * b 3 + 2 * t ^ 2
      * s * a 1 * a 2 * a 3 * b 0 * b 1 * b 3 - 2 * t ^ 2 * s * a 1 * a 2 * b 0 * b 1 * b 3 ^ 2 - 2 * t ^ 2 * s * a
      1 * a 2 * b 0 * b 1 * b 3 + 2 * t ^ 2 * s * a 1 * a 2 * b 0 * b 3 ^ 2 + 2 * t ^ 2 * s * a 1 * a 2 * b 0 * b 3
      - 2 * t ^ 2 * s * a 1 * a 3 ^ 2 * b 0 * b 1 * b 2 + 2 * t ^ 2 * s * a 1 * a 3 * b 0 * b 1 * b 2 * b 3 - 2 * t
      ^ 2 * s * a 1 * a 3 * b 0 * b 1 * b 2 - 2 * t ^ 2 * s * a 1 * a 3 * b 0 * b 2 * b 3 + 4 * t ^ 2 * a 1 * a 2 *
      b 0 * b 1 * b 3 ^ 2 + 4 * t ^ 2 * a 1 * a 2 * b 0 * b 1 * b 3 - 4 * t ^ 2 * a 1 * a 3 * b 0 * b 1 * b 2 * b 3
      - 2 * t * s ^ 2 * a 1 ^ 2 * a 2 * a 3 * b 0 * b 3 + 2 * t * s ^ 2 * a 1 ^ 2 * a 2 * b 0 * b 3 ^ 2 + 2 * t * s
      ^ 2 * a 1 ^ 2 * a 2 * b 0 * b 3 + 2 * t * s ^ 2 * a 1 ^ 2 * a 3 ^ 2 * b 0 * b 2 - 2 * t * s ^ 2 * a 1 ^ 2 * a
      3 * b 0 * b 2 * b 3 + 2 * t * s ^ 2 * a 1 ^ 2 * a 3 * b 0 * b 2 + 2 * t * s ^ 2 * a 1 * a 2 * a 3 * b 0 * b 1
      * b 3 - 2 * t * s ^ 2 * a 1 * a 2 * a 3 * b 0 * b 3 + 2 * t * s ^ 2 * a 1 * a 2 * b 0 * b 3 ^ 2 + 2 * t * s ^
      2 * a 1 * a 2 * b 0 * b 3 - 2 * t * s ^ 2 * a 1 * a 3 ^ 2 * b 0 * b 1 * b 2 + 2 * t * s ^ 2 * a 1 * a 3 ^ 2 *
      b 0 * b 2 - 2 * t * s ^ 2 * a 1 * a 3 * b 0 * b 1 * b 2 - 2 * t * s ^ 2 * a 1 * a 3 * b 0 * b 2 * b 3 + 2 * t
      * s ^ 2 * a 1 * a 3 * b 0 * b 2 + 2 * t * s * a 1 ^ 2 * a 2 * a 3 * b 0 * b 3 - 2 * t * s * a 1 ^ 2 * a 2 * b
      0 * b 3 ^ 2 - 2 * t * s * a 1 ^ 2 * a 2 * b 0 * b 3 - 2 * t * s * a 1 ^ 2 * a 3 ^ 2 * b 0 * b 2 + 2 * t * s *
      a 1 ^ 2 * a 3 * b 0 * b 2 * b 3 - 2 * t * s * a 1 ^ 2 * a 3 * b 0 * b 2 - 2 * t * s * a 1 * a 2 * a 3 * b 0 *
      b 1 * b 3 + 2 * t * s * a 1 * a 2 * a 3 * b 0 * b 3 + 2 * t * s * a 1 * a 2 * b 0 * b 1 * b 3 ^ 2 + 2 * t * s
      * a 1 * a 2 * b 0 * b 1 * b 3 - 2 * t * s * a 1 * a 2 * b 0 * b 3 ^ 2 - 2 * t * s * a 1 * a 2 * b 0 * b 3 + 2
      * t * s * a 1 * a 3 ^ 2 * b 0 * b 1 * b 2 - 2 * t * s * a 1 * a 3 ^ 2 * b 0 * b 2 - 2 * t * s * a 1 * a 3 * b
      0 * b 1 * b 2 * b 3 + 2 * t * s * a 1 * a 3 * b 0 * b 1 * b 2 + 2 * t * s * a 1 * a 3 * b 0 * b 2 * b 3 - 2 *
      t * s * a 1 * a 3 * b 0 * b 2 - 2 * t * a 1 * a 2 * b 0 * b 1 * b 3 ^ 2 - 2 * t * a 1 * a 2 * b 0 * b 1 * b 3
      + 2 * t * a 1 * a 3 * b 0 * b 1 * b 2 * b 3 - 2 * s ^ 3 * a 1 ^ 2 * a 2 * a 3 * b 0 * b 3 + 2 * s ^ 3 * a 1 ^
      2 * a 3 ^ 2 * b 0 * b 2 + 2 * s ^ 3 * a 1 ^ 2 * a 3 * b 0 * b 2 - 2 * s ^ 3 * a 1 * a 2 * a 3 * b 0 * b 3 + 2
      * s ^ 3 * a 1 * a 3 ^ 2 * b 0 * b 2 + 2 * s ^ 3 * a 1 * a 3 * b 0 * b 2 + 4 * s ^ 2 * a 1 ^ 2 * a 2 * a 3 * b
      0 * b 3 - 4 * s ^ 2 * a 1 ^ 2 * a 3 ^ 2 * b 0 * b 2 - 4 * s ^ 2 * a 1 ^ 2 * a 3 * b 0 * b 2 + 4 * s ^ 2 * a 1
      * a 2 * a 3 * b 0 * b 3 - 4 * s ^ 2 * a 1 * a 3 ^ 2 * b 0 * b 2 - 4 * s ^ 2 * a 1 * a 3 * b 0 * b 2 - 2 * s *
      a 1 ^ 2 * a 2 * a 3 * b 0 * b 3 + 2 * s * a 1 ^ 2 * a 3 ^ 2 * b 0 * b 2 + 2 * s * a 1 ^ 2 * a 3 * b 0 * b 2 -
      2 * s * a 1 * a 2 * a 3 * b 0 * b 3 + 2 * s * a 1 * a 3 ^ 2 * b 0 * b 2 + 2 * s * a 1 * a 3 * b 0 * b 2

theorem h8_L0 (a b : Fin 4 → ℝ) : h8_ca_0_0 a b * h8_cx_0_0 a b + h8_cc_0_0 a b * h8_cy_0_0 a b + h8_ce_0_0 a b *
      h8_ch_0_0 a b + h8_cp_0_0 a b * h8_cq_0_0 a b - h8_cf_0_0 a b * h8_cg_0_0 a b - h8_cn_0_0 a b * h8_cs_0_0 a b
      = h8_R0 (1 + a 1 + a 2 + a 3) (1 + tot b) a b := by
  simp only [h8_R0, tot, h8_ca_0_0, h8_cc_0_0, h8_ce_0_0, h8_cf_0_0, h8_cg_0_0, h8_ch_0_0, h8_cn_0_0, h8_cp_0_0,
      h8_cq_0_0, h8_cs_0_0, h8_cx_0_0, h8_cy_0_0]
  ring

def h8_R1 (t s : ℝ) (a b : Fin 4 → ℝ) : ℝ := 2 * t ^ 3 * a 2 * b 1 ^ 2 * b 3 ^ 2 + 2 * t ^ 3 * a 2 * b 1 ^ 2 * b 3
      + 2 * t ^ 3 * a 2 * b 1 * b 3 ^ 2 + 2 * t ^ 3 * a 2 * b 1 * b 3 - 2 * t ^ 3 * a 3 * b 1 ^ 2 * b 2 * b 3 - 2 *
      t ^ 3 * a 3 * b 1 * b 2 * b 3 - 2 * t ^ 2 * s * a 1 * a 2 * b 1 * b 3 ^ 2 - 2 * t ^ 2 * s * a 1 * a 2 * b 1 *
      b 3 + 2 * t ^ 2 * s * a 1 * a 3 * b 1 * b 2 * b 3 - 2 * t ^ 2 * s * a 2 * a 3 * b 1 ^ 2 * b 3 - 2 * t ^ 2 * s
      * a 2 * a 3 * b 1 * b 3 + 2 * t ^ 2 * s * a 2 * b 1 ^ 2 * b 3 ^ 2 + 2 * t ^ 2 * s * a 2 * b 1 ^ 2 * b 3 + 2 *
      t ^ 2 * s * a 2 * b 1 * b 3 ^ 2 + 2 * t ^ 2 * s * a 2 * b 1 * b 3 + 2 * t ^ 2 * s * a 3 ^ 2 * b 1 ^ 2 * b 2 +
      2 * t ^ 2 * s * a 3 ^ 2 * b 1 * b 2 - 2 * t ^ 2 * s * a 3 * b 1 ^ 2 * b 2 * b 3 + 2 * t ^ 2 * s * a 3 * b 1 ^
      2 * b 2 - 2 * t ^ 2 * s * a 3 * b 1 * b 2 * b 3 + 2 * t ^ 2 * s * a 3 * b 1 * b 2 - 6 * t ^ 2 * a 1 * a 2 * b
      0 * b 1 * b 3 ^ 2 - 6 * t ^ 2 * a 1 * a 2 * b 0 * b 1 * b 3 + 6 * t ^ 2 * a 1 * a 3 * b 0 * b 1 * b 2 * b 3 -
      4 * t ^ 2 * a 2 * b 1 ^ 2 * b 3 ^ 2 - 4 * t ^ 2 * a 2 * b 1 ^ 2 * b 3 - 4 * t ^ 2 * a 2 * b 1 * b 3 ^ 2 - 4 *
      t ^ 2 * a 2 * b 1 * b 3 + 4 * t ^ 2 * a 3 * b 1 ^ 2 * b 2 * b 3 + 4 * t ^ 2 * a 3 * b 1 * b 2 * b 3 + 2 * t *
      s ^ 2 * a 1 * a 2 * a 3 * b 1 * b 3 - 2 * t * s ^ 2 * a 1 * a 2 * b 1 * b 3 ^ 2 - 2 * t * s ^ 2 * a 1 * a 2 *
      b 1 * b 3 - 2 * t * s ^ 2 * a 1 * a 3 ^ 2 * b 1 * b 2 + 2 * t * s ^ 2 * a 1 * a 3 * b 1 * b 2 * b 3 - 2 * t *
      s ^ 2 * a 1 * a 3 * b 1 * b 2 - 2 * t * s ^ 2 * a 2 * a 3 * b 1 ^ 2 * b 3 - 2 * t * s ^ 2 * a 2 * a 3 * b 1 *
      b 3 + 2 * t * s ^ 2 * a 3 ^ 2 * b 1 ^ 2 * b 2 + 2 * t * s ^ 2 * a 3 ^ 2 * b 1 * b 2 + 2 * t * s ^ 2 * a 3 * b
      1 ^ 2 * b 2 + 2 * t * s ^ 2 * a 3 * b 1 * b 2 + 4 * t * s * a 1 ^ 2 * a 2 * b 0 * b 3 ^ 2 + 4 * t * s * a 1 ^
      2 * a 2 * b 0 * b 3 - 4 * t * s * a 1 ^ 2 * a 3 * b 0 * b 2 * b 3 + 4 * t * s * a 1 * a 2 * a 3 * b 0 * b 1 *
      b 3 - 2 * t * s * a 1 * a 2 * a 3 * b 1 * b 3 - 4 * t * s * a 1 * a 2 * b 0 * b 1 * b 3 ^ 2 - 4 * t * s * a 1
      * a 2 * b 0 * b 1 * b 3 + 4 * t * s * a 1 * a 2 * b 0 * b 3 ^ 2 + 4 * t * s * a 1 * a 2 * b 0 * b 3 + 2 * t *
      s * a 1 * a 2 * b 1 * b 3 ^ 2 + 2 * t * s * a 1 * a 2 * b 1 * b 3 - 4 * t * s * a 1 * a 3 ^ 2 * b 0 * b 1 * b
      2 + 2 * t * s * a 1 * a 3 ^ 2 * b 1 * b 2 + 4 * t * s * a 1 * a 3 * b 0 * b 1 * b 2 * b 3 - 4 * t * s * a 1 *
      a 3 * b 0 * b 1 * b 2 - 4 * t * s * a 1 * a 3 * b 0 * b 2 * b 3 - 2 * t * s * a 1 * a 3 * b 1 * b 2 * b 3 + 2
      * t * s * a 1 * a 3 * b 1 * b 2 + 2 * t * s * a 2 * a 3 * b 1 ^ 2 * b 3 + 2 * t * s * a 2 * a 3 * b 1 * b 3 -
      2 * t * s * a 2 * b 1 ^ 2 * b 3 ^ 2 - 2 * t * s * a 2 * b 1 ^ 2 * b 3 - 2 * t * s * a 2 * b 1 * b 3 ^ 2 - 2 *
      t * s * a 2 * b 1 * b 3 - 2 * t * s * a 3 ^ 2 * b 1 ^ 2 * b 2 - 2 * t * s * a 3 ^ 2 * b 1 * b 2 + 2 * t * s *
      a 3 * b 1 ^ 2 * b 2 * b 3 - 2 * t * s * a 3 * b 1 ^ 2 * b 2 + 2 * t * s * a 3 * b 1 * b 2 * b 3 - 2 * t * s *
      a 3 * b 1 * b 2 + 8 * t * a 1 * a 2 * b 0 * b 1 * b 3 ^ 2 + 8 * t * a 1 * a 2 * b 0 * b 1 * b 3 - 8 * t * a 1
      * a 3 * b 0 * b 1 * b 2 * b 3 + 2 * t * a 2 * b 1 ^ 2 * b 3 ^ 2 + 2 * t * a 2 * b 1 ^ 2 * b 3 + 2 * t * a 2 *
      b 1 * b 3 ^ 2 + 2 * t * a 2 * b 1 * b 3 - 2 * t * a 3 * b 1 ^ 2 * b 2 * b 3 - 2 * t * a 3 * b 1 * b 2 * b 3 +
      2 * s ^ 3 * a 1 * a 2 * a 3 * b 1 * b 3 - 2 * s ^ 3 * a 1 * a 3 ^ 2 * b 1 * b 2 - 2 * s ^ 3 * a 1 * a 3 * b 1
      * b 2 - 2 * s ^ 2 * a 1 ^ 2 * a 2 * a 3 * b 0 * b 3 + 2 * s ^ 2 * a 1 ^ 2 * a 2 * b 0 * b 3 ^ 2 + 2 * s ^ 2 *
      a 1 ^ 2 * a 2 * b 0 * b 3 + 2 * s ^ 2 * a 1 ^ 2 * a 3 ^ 2 * b 0 * b 2 - 2 * s ^ 2 * a 1 ^ 2 * a 3 * b 0 * b 2
      * b 3 + 2 * s ^ 2 * a 1 ^ 2 * a 3 * b 0 * b 2 + 2 * s ^ 2 * a 1 * a 2 * a 3 * b 0 * b 1 * b 3 - 2 * s ^ 2 * a
      1 * a 2 * a 3 * b 0 * b 3 - 4 * s ^ 2 * a 1 * a 2 * a 3 * b 1 * b 3 + 2 * s ^ 2 * a 1 * a 2 * b 0 * b 3 ^ 2 +
      2 * s ^ 2 * a 1 * a 2 * b 0 * b 3 - 2 * s ^ 2 * a 1 * a 3 ^ 2 * b 0 * b 1 * b 2 + 2 * s ^ 2 * a 1 * a 3 ^ 2 *
      b 0 * b 2 + 4 * s ^ 2 * a 1 * a 3 ^ 2 * b 1 * b 2 - 2 * s ^ 2 * a 1 * a 3 * b 0 * b 1 * b 2 - 2 * s ^ 2 * a 1
      * a 3 * b 0 * b 2 * b 3 + 2 * s ^ 2 * a 1 * a 3 * b 0 * b 2 + 4 * s ^ 2 * a 1 * a 3 * b 1 * b 2 + 2 * s * a 1
      ^ 2 * a 2 * a 3 * b 0 * b 3 - 2 * s * a 1 ^ 2 * a 2 * b 0 * b 3 ^ 2 - 2 * s * a 1 ^ 2 * a 2 * b 0 * b 3 - 2 *
      s * a 1 ^ 2 * a 3 ^ 2 * b 0 * b 2 + 2 * s * a 1 ^ 2 * a 3 * b 0 * b 2 * b 3 - 2 * s * a 1 ^ 2 * a 3 * b 0 * b
      2 - 2 * s * a 1 * a 2 * a 3 * b 0 * b 1 * b 3 + 2 * s * a 1 * a 2 * a 3 * b 0 * b 3 + 2 * s * a 1 * a 2 * a 3
      * b 1 * b 3 + 2 * s * a 1 * a 2 * b 0 * b 1 * b 3 ^ 2 + 2 * s * a 1 * a 2 * b 0 * b 1 * b 3 - 2 * s * a 1 * a
      2 * b 0 * b 3 ^ 2 - 2 * s * a 1 * a 2 * b 0 * b 3 + 2 * s * a 1 * a 3 ^ 2 * b 0 * b 1 * b 2 - 2 * s * a 1 * a
      3 ^ 2 * b 0 * b 2 - 2 * s * a 1 * a 3 ^ 2 * b 1 * b 2 - 2 * s * a 1 * a 3 * b 0 * b 1 * b 2 * b 3 + 2 * s * a
      1 * a 3 * b 0 * b 1 * b 2 + 2 * s * a 1 * a 3 * b 0 * b 2 * b 3 - 2 * s * a 1 * a 3 * b 0 * b 2 - 2 * s * a 1
      * a 3 * b 1 * b 2 - 2 * a 1 * a 2 * b 0 * b 1 * b 3 ^ 2 - 2 * a 1 * a 2 * b 0 * b 1 * b 3 + 2 * a 1 * a 3 * b
      0 * b 1 * b 2 * b 3

theorem h8_L1 (a b : Fin 4 → ℝ) : h8_ca_0_0 a b * h8_cx_0_1 a b + h8_ca_0_1 a b * h8_cx_0_0 a b + h8_cc_0_0 a b *
      h8_cy_0_1 a b + h8_cc_0_1 a b * h8_cy_0_0 a b + h8_ce_0_0 a b * h8_ch_0_1 a b + h8_ce_0_1 a b * h8_ch_0_0 a b
      + h8_cp_0_0 a b * h8_cq_0_1 a b + h8_cp_0_1 a b * h8_cq_0_0 a b - h8_cf_0_0 a b * h8_cg_0_1 a b - h8_cf_0_1 a
      b * h8_cg_0_0 a b - h8_cn_0_0 a b * h8_cs_0_1 a b - h8_cn_0_1 a b * h8_cs_0_0 a b = h8_R1 (1 + a 1 + a 2 + a
      3) (1 + tot b) a b := by
  simp only [h8_R1, tot, h8_ca_0_0, h8_ca_0_1, h8_cc_0_0, h8_cc_0_1, h8_ce_0_0, h8_ce_0_1, h8_cf_0_0, h8_cf_0_1,
      h8_cg_0_0, h8_cg_0_1, h8_ch_0_0, h8_ch_0_1, h8_cn_0_0, h8_cn_0_1, h8_cp_0_0, h8_cp_0_1, h8_cq_0_0, h8_cq_0_1,
      h8_cs_0_0, h8_cs_0_1, h8_cx_0_0, h8_cx_0_1, h8_cy_0_0, h8_cy_0_1]
  ring

def h8_R2 (t s : ℝ) (a b : Fin 4 → ℝ) : ℝ := 6 * t ^ 2 * a 2 * b 1 ^ 2 * b 3 ^ 2 + 6 * t ^ 2 * a 2 * b 1 ^ 2 * b 3
      + 6 * t ^ 2 * a 2 * b 1 * b 3 ^ 2 + 6 * t ^ 2 * a 2 * b 1 * b 3 - 6 * t ^ 2 * a 3 * b 1 ^ 2 * b 2 * b 3 - 6 *
      t ^ 2 * a 3 * b 1 * b 2 * b 3 - 4 * t * s * a 1 * a 2 * b 1 * b 3 ^ 2 - 4 * t * s * a 1 * a 2 * b 1 * b 3 + 4
      * t * s * a 1 * a 3 * b 1 * b 2 * b 3 - 4 * t * s * a 2 * a 3 * b 1 ^ 2 * b 3 - 4 * t * s * a 2 * a 3 * b 1 *
      b 3 + 4 * t * s * a 2 * b 1 ^ 2 * b 3 ^ 2 + 4 * t * s * a 2 * b 1 ^ 2 * b 3 + 4 * t * s * a 2 * b 1 * b 3 ^ 2
      + 4 * t * s * a 2 * b 1 * b 3 + 4 * t * s * a 3 ^ 2 * b 1 ^ 2 * b 2 + 4 * t * s * a 3 ^ 2 * b 1 * b 2 - 4 * t
      * s * a 3 * b 1 ^ 2 * b 2 * b 3 + 4 * t * s * a 3 * b 1 ^ 2 * b 2 - 4 * t * s * a 3 * b 1 * b 2 * b 3 + 4 * t
      * s * a 3 * b 1 * b 2 - 6 * t * a 1 * a 2 * b 0 * b 1 * b 3 ^ 2 - 6 * t * a 1 * a 2 * b 0 * b 1 * b 3 + 6 * t
      * a 1 * a 3 * b 0 * b 1 * b 2 * b 3 - 8 * t * a 2 * b 1 ^ 2 * b 3 ^ 2 - 8 * t * a 2 * b 1 ^ 2 * b 3 - 8 * t *
      a 2 * b 1 * b 3 ^ 2 - 8 * t * a 2 * b 1 * b 3 + 8 * t * a 3 * b 1 ^ 2 * b 2 * b 3 + 8 * t * a 3 * b 1 * b 2 *
      b 3 + 2 * s ^ 2 * a 1 * a 2 * a 3 * b 1 * b 3 - 2 * s ^ 2 * a 1 * a 2 * b 1 * b 3 ^ 2 - 2 * s ^ 2 * a 1 * a 2
      * b 1 * b 3 - 2 * s ^ 2 * a 1 * a 3 ^ 2 * b 1 * b 2 + 2 * s ^ 2 * a 1 * a 3 * b 1 * b 2 * b 3 - 2 * s ^ 2 * a
      1 * a 3 * b 1 * b 2 - 2 * s ^ 2 * a 2 * a 3 * b 1 ^ 2 * b 3 - 2 * s ^ 2 * a 2 * a 3 * b 1 * b 3 + 2 * s ^ 2 *
      a 3 ^ 2 * b 1 ^ 2 * b 2 + 2 * s ^ 2 * a 3 ^ 2 * b 1 * b 2 + 2 * s ^ 2 * a 3 * b 1 ^ 2 * b 2 + 2 * s ^ 2 * a 3
      * b 1 * b 2 + 2 * s * a 1 ^ 2 * a 2 * b 0 * b 3 ^ 2 + 2 * s * a 1 ^ 2 * a 2 * b 0 * b 3 - 2 * s * a 1 ^ 2 * a
      3 * b 0 * b 2 * b 3 + 2 * s * a 1 * a 2 * a 3 * b 0 * b 1 * b 3 - 2 * s * a 1 * a 2 * a 3 * b 1 * b 3 - 2 * s
      * a 1 * a 2 * b 0 * b 1 * b 3 ^ 2 - 2 * s * a 1 * a 2 * b 0 * b 1 * b 3 + 2 * s * a 1 * a 2 * b 0 * b 3 ^ 2 +
      2 * s * a 1 * a 2 * b 0 * b 3 + 2 * s * a 1 * a 2 * b 1 * b 3 ^ 2 + 2 * s * a 1 * a 2 * b 1 * b 3 - 2 * s * a
      1 * a 3 ^ 2 * b 0 * b 1 * b 2 + 2 * s * a 1 * a 3 ^ 2 * b 1 * b 2 + 2 * s * a 1 * a 3 * b 0 * b 1 * b 2 * b 3
      - 2 * s * a 1 * a 3 * b 0 * b 1 * b 2 - 2 * s * a 1 * a 3 * b 0 * b 2 * b 3 - 2 * s * a 1 * a 3 * b 1 * b 2 *
      b 3 + 2 * s * a 1 * a 3 * b 1 * b 2 + 2 * s * a 2 * a 3 * b 1 ^ 2 * b 3 + 2 * s * a 2 * a 3 * b 1 * b 3 - 2 *
      s * a 2 * b 1 ^ 2 * b 3 ^ 2 - 2 * s * a 2 * b 1 ^ 2 * b 3 - 2 * s * a 2 * b 1 * b 3 ^ 2 - 2 * s * a 2 * b 1 *
      b 3 - 2 * s * a 3 ^ 2 * b 1 ^ 2 * b 2 - 2 * s * a 3 ^ 2 * b 1 * b 2 + 2 * s * a 3 * b 1 ^ 2 * b 2 * b 3 - 2 *
      s * a 3 * b 1 ^ 2 * b 2 + 2 * s * a 3 * b 1 * b 2 * b 3 - 2 * s * a 3 * b 1 * b 2 + 4 * a 1 * a 2 * b 0 * b 1
      * b 3 ^ 2 + 4 * a 1 * a 2 * b 0 * b 1 * b 3 - 4 * a 1 * a 3 * b 0 * b 1 * b 2 * b 3 + 2 * a 2 * b 1 ^ 2 * b 3
      ^ 2 + 2 * a 2 * b 1 ^ 2 * b 3 + 2 * a 2 * b 1 * b 3 ^ 2 + 2 * a 2 * b 1 * b 3 - 2 * a 3 * b 1 ^ 2 * b 2 * b 3
      - 2 * a 3 * b 1 * b 2 * b 3

theorem h8_L2 (a b : Fin 4 → ℝ) : h8_ca_0_0 a b * h8_cx_0_2 a b + h8_ca_0_1 a b * h8_cx_0_1 a b + h8_ca_0_2 a b *
      h8_cx_0_0 a b + h8_cc_0_0 a b * h8_cy_0_2 a b + h8_cc_0_1 a b * h8_cy_0_1 a b + h8_cc_0_2 a b * h8_cy_0_0 a b
      + h8_ce_0_0 a b * h8_ch_0_2 a b + h8_ce_0_1 a b * h8_ch_0_1 a b + h8_ce_0_2 a b * h8_ch_0_0 a b + h8_cp_0_0 a
      b * h8_cq_0_2 a b + h8_cp_0_1 a b * h8_cq_0_1 a b + h8_cp_0_2 a b * h8_cq_0_0 a b - h8_cf_0_0 a b * h8_cg_0_2
      a b - h8_cf_0_1 a b * h8_cg_0_1 a b - h8_cf_0_2 a b * h8_cg_0_0 a b - h8_cn_0_0 a b * h8_cs_0_2 a b -
      h8_cn_0_1 a b * h8_cs_0_1 a b - h8_cn_0_2 a b * h8_cs_0_0 a b = h8_R2 (1 + a 1 + a 2 + a 3) (1 + tot b) a b
      := by
  simp only [h8_R2, tot, h8_ca_0_0, h8_ca_0_1, h8_ca_0_2, h8_cc_0_0, h8_cc_0_1, h8_cc_0_2, h8_ce_0_0, h8_ce_0_1,
      h8_ce_0_2, h8_cf_0_0, h8_cf_0_1, h8_cf_0_2, h8_cg_0_0, h8_cg_0_1, h8_cg_0_2, h8_ch_0_0, h8_ch_0_1, h8_ch_0_2,
      h8_cn_0_0, h8_cn_0_1, h8_cn_0_2, h8_cp_0_0, h8_cp_0_1, h8_cp_0_2, h8_cq_0_0, h8_cq_0_1, h8_cq_0_2, h8_cs_0_0,
      h8_cs_0_1, h8_cs_0_2, h8_cx_0_0, h8_cx_0_1, h8_cx_0_2, h8_cy_0_0, h8_cy_0_1, h8_cy_0_2]
  ring

def h8_R3 (t s : ℝ) (a b : Fin 4 → ℝ) : ℝ := 6 * t * a 2 * b 1 ^ 2 * b 3 ^ 2 + 6 * t * a 2 * b 1 ^ 2 * b 3 + 6 * t
      * a 2 * b 1 * b 3 ^ 2 + 6 * t * a 2 * b 1 * b 3 - 6 * t * a 3 * b 1 ^ 2 * b 2 * b 3 - 6 * t * a 3 * b 1 * b 2
      * b 3 - 2 * s * a 1 * a 2 * b 1 * b 3 ^ 2 - 2 * s * a 1 * a 2 * b 1 * b 3 + 2 * s * a 1 * a 3 * b 1 * b 2 * b
      3 - 2 * s * a 2 * a 3 * b 1 ^ 2 * b 3 - 2 * s * a 2 * a 3 * b 1 * b 3 + 2 * s * a 2 * b 1 ^ 2 * b 3 ^ 2 + 2 *
      s * a 2 * b 1 ^ 2 * b 3 + 2 * s * a 2 * b 1 * b 3 ^ 2 + 2 * s * a 2 * b 1 * b 3 + 2 * s * a 3 ^ 2 * b 1 ^ 2 *
      b 2 + 2 * s * a 3 ^ 2 * b 1 * b 2 - 2 * s * a 3 * b 1 ^ 2 * b 2 * b 3 + 2 * s * a 3 * b 1 ^ 2 * b 2 - 2 * s *
      a 3 * b 1 * b 2 * b 3 + 2 * s * a 3 * b 1 * b 2 - 2 * a 1 * a 2 * b 0 * b 1 * b 3 ^ 2 - 2 * a 1 * a 2 * b 0 *
      b 1 * b 3 + 2 * a 1 * a 3 * b 0 * b 1 * b 2 * b 3 - 4 * a 2 * b 1 ^ 2 * b 3 ^ 2 - 4 * a 2 * b 1 ^ 2 * b 3 - 4
      * a 2 * b 1 * b 3 ^ 2 - 4 * a 2 * b 1 * b 3 + 4 * a 3 * b 1 ^ 2 * b 2 * b 3 + 4 * a 3 * b 1 * b 2 * b 3

theorem h8_L3 (a b : Fin 4 → ℝ) : h8_ca_0_1 a b * h8_cx_0_2 a b + h8_ca_0_2 a b * h8_cx_0_1 a b + h8_cc_0_1 a b *
      h8_cy_0_2 a b + h8_cc_0_2 a b * h8_cy_0_1 a b + h8_ce_0_1 a b * h8_ch_0_2 a b + h8_ce_0_2 a b * h8_ch_0_1 a b
      + h8_cp_0_1 a b * h8_cq_0_2 a b + h8_cp_0_2 a b * h8_cq_0_1 a b - h8_cf_0_1 a b * h8_cg_0_2 a b - h8_cf_0_2 a
      b * h8_cg_0_1 a b - h8_cn_0_1 a b * h8_cs_0_2 a b - h8_cn_0_2 a b * h8_cs_0_1 a b = h8_R3 (1 + a 1 + a 2 + a
      3) (1 + tot b) a b := by
  simp only [h8_R3, tot, h8_ca_0_1, h8_ca_0_2, h8_cc_0_1, h8_cc_0_2, h8_ce_0_1, h8_ce_0_2, h8_cf_0_1, h8_cf_0_2,
      h8_cg_0_1, h8_cg_0_2, h8_ch_0_1, h8_ch_0_2, h8_cn_0_1, h8_cn_0_2, h8_cp_0_1, h8_cp_0_2, h8_cq_0_1, h8_cq_0_2,
      h8_cs_0_1, h8_cs_0_2, h8_cx_0_1, h8_cx_0_2, h8_cy_0_1, h8_cy_0_2]
  ring

def h8_R4 (t s : ℝ) (a b : Fin 4 → ℝ) : ℝ := 2 * a 2 * b 1 ^ 2 * b 3 ^ 2 + 2 * a 2 * b 1 ^ 2 * b 3 + 2 * a 2 * b 1
      * b 3 ^ 2 + 2 * a 2 * b 1 * b 3 - 2 * a 3 * b 1 ^ 2 * b 2 * b 3 - 2 * a 3 * b 1 * b 2 * b 3

theorem h8_L4 (a b : Fin 4 → ℝ) : h8_ca_0_2 a b * h8_cx_0_2 a b + h8_cc_0_2 a b * h8_cy_0_2 a b + h8_ce_0_2 a b *
      h8_ch_0_2 a b + h8_cp_0_2 a b * h8_cq_0_2 a b - h8_cf_0_2 a b * h8_cg_0_2 a b - h8_cn_0_2 a b * h8_cs_0_2 a b
      = h8_R4 (1 + a 1 + a 2 + a 3) (1 + tot b) a b := by
  simp only [h8_R4, tot, h8_ca_0_2, h8_cc_0_2, h8_ce_0_2, h8_cf_0_2, h8_cg_0_2, h8_ch_0_2, h8_cn_0_2, h8_cp_0_2,
      h8_cq_0_2, h8_cs_0_2, h8_cx_0_2, h8_cy_0_2]
  ring

theorem h8_R (t s : ℝ) (a b : Fin 4 → ℝ) (ht : 1 + tot a = a 0 + t) (hs : 1 + tot b = s) : coeffRight_8 a b =
    a 0 ^ 0 * h8_R0 t s a b + a 0 ^ 1 * h8_R1 t s a b + a 0 ^ 2 * h8_R2 t s a b + a 0 ^ 3 * h8_R3 t s a b + a 0 ^ 4
      * h8_R4 t s a b := by
  simp only [coeffRight_8, ht, hs, twoLeavesMonos_4, h8_R0, h8_R1, h8_R2, h8_R3, h8_R4, mv, mo]
  ring

theorem twoLeaves_coeff_8 (a b : Fin 4 → ℝ) : coeffLeft_8 a b = coeffRight_8 a b := by
  rw [h8_R (1 + a 1 + a 2 + a 3) (1 + tot b) a b (by simp only [tot]; ring) rfl]
  simp only [coeffLeft_8, h8_ca_0, h8_cc_0, h8_ce_0, h8_cf_0, h8_cg_0, h8_ch_0, h8_cn_0, h8_cp_0, h8_cq_0, h8_cs_0,
      h8_cx_0, h8_cy_0, ← h8_L0, ← h8_L1, ← h8_L2, ← h8_L3, ← h8_L4]
  ring

end Stars
