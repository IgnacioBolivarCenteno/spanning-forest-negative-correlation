import Stars.BaseCases.TwoLeavesLists

/-!
# Two leaves: the coefficient of the monomial number 23, split by the powers of `a 0`
-/

open KGW
namespace Stars

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def h23_ca_0_0 (a b : Fin 4 → ℝ) : ℝ := a 1 ^ 2 * b 3 ^ 2 + a 1 ^ 2 * b 3 + 2 * a 1 * a 2 * b 3 ^ 2 + 2 * a 1 * a 2
      * b 3 - 2 * a 1 * a 3 * b 0 * b 3 - 2 * a 1 * a 3 * b 1 * b 3 - 2 * a 1 * a 3 * b 2 * b 3 + a 1 * b 3 ^ 2 + a
      1 * b 3 + a 2 ^ 2 * b 3 ^ 2 + a 2 ^ 2 * b 3 - 2 * a 2 * a 3 * b 0 * b 3 - 2 * a 2 * a 3 * b 1 * b 3 - 2 * a 2
      * a 3 * b 2 * b 3 + a 2 * b 3 ^ 2 + a 2 * b 3 + a 3 ^ 2 * b 0 ^ 2 + 2 * a 3 ^ 2 * b 0 * b 1 + 2 * a 3 ^ 2 * b
      0 * b 2 + a 3 ^ 2 * b 0 + a 3 ^ 2 * b 1 ^ 2 + 2 * a 3 ^ 2 * b 1 * b 2 + a 3 ^ 2 * b 1 + a 3 ^ 2 * b 2 ^ 2 + a
      3 ^ 2 * b 2 + a 3 * b 0 ^ 2 + 2 * a 3 * b 0 * b 1 + 2 * a 3 * b 0 * b 2 + a 3 * b 0 + a 3 * b 1 ^ 2 + 2 * a 3
      * b 1 * b 2 + a 3 * b 1 + a 3 * b 2 ^ 2 + a 3 * b 2

def h23_ca_0_1 (a b : Fin 4 → ℝ) : ℝ := 2 * a 1 * b 3 ^ 2 + 2 * a 1 * b 3 + 2 * a 2 * b 3 ^ 2 + 2 * a 2 * b 3 - 2 *
      a 3 * b 0 * b 3 - 2 * a 3 * b 1 * b 3 - 2 * a 3 * b 2 * b 3 + b 3 ^ 2 + b 3

def h23_ca_0_2 (a b : Fin 4 → ℝ) : ℝ := b 3 ^ 2 + b 3

theorem h23_ca_0 (a b : Fin 4 → ℝ) : ca_0 a b = a 0 ^ 0 * h23_ca_0_0 a b + a 0 ^ 1 * h23_ca_0_1 a b + a 0 ^ 2 *
      h23_ca_0_2 a b := by
  simp only [ca_0_eq, h23_ca_0_0, h23_ca_0_1, h23_ca_0_2]
  ring

def h23_cd_0_0 (a b : Fin 4 → ℝ) : ℝ := a 1 ^ 2 * b 0 ^ 2 + a 1 ^ 2 * b 0 + 2 * a 1 * a 2 * b 0 ^ 2 + 2 * a 1 * a 2
      * b 0 + 2 * a 1 * a 3 * b 0 ^ 2 + 2 * a 1 * a 3 * b 0 + a 1 * b 0 ^ 2 + a 1 * b 0 + a 2 ^ 2 * b 0 ^ 2 + a 2 ^
      2 * b 0 + 2 * a 2 * a 3 * b 0 ^ 2 + 2 * a 2 * a 3 * b 0 + a 2 * b 0 ^ 2 + a 2 * b 0 + a 3 ^ 2 * b 0 ^ 2 + a 3
      ^ 2 * b 0 + a 3 * b 0 ^ 2 + a 3 * b 0

def h23_cd_0_1 (a b : Fin 4 → ℝ) : ℝ := - 2 * a 1 * b 0 * b 1 - 2 * a 1 * b 0 * b 2 - 2 * a 1 * b 0 * b 3 - 2 * a 2
      * b 0 * b 1 - 2 * a 2 * b 0 * b 2 - 2 * a 2 * b 0 * b 3 - 2 * a 3 * b 0 * b 1 - 2 * a 3 * b 0 * b 2 - 2 * a 3
      * b 0 * b 3 + b 1 ^ 2 + 2 * b 1 * b 2 + 2 * b 1 * b 3 + b 1 + b 2 ^ 2 + 2 * b 2 * b 3 + b 2 + b 3 ^ 2 + b 3

def h23_cd_0_2 (a b : Fin 4 → ℝ) : ℝ := b 1 ^ 2 + 2 * b 1 * b 2 + 2 * b 1 * b 3 + b 1 + b 2 ^ 2 + 2 * b 2 * b 3 + b
      2 + b 3 ^ 2 + b 3

theorem h23_cd_0 (a b : Fin 4 → ℝ) : cd_0 a b = a 0 ^ 0 * h23_cd_0_0 a b + a 0 ^ 1 * h23_cd_0_1 a b + a 0 ^ 2 *
      h23_cd_0_2 a b := by
  simp only [cd_0_eq, h23_cd_0_0, h23_cd_0_1, h23_cd_0_2]
  ring

def h23_ce_0_0 (a b : Fin 4 → ℝ) : ℝ := - a 1 ^ 2 * b 0 * b 2 + a 1 * a 2 * b 0 ^ 2 + a 1 * a 2 * b 0 * b 1 - a 1 *
      a 2 * b 0 * b 2 + a 1 * a 2 * b 0 * b 3 + a 1 * a 2 * b 0 - 2 * a 1 * a 3 * b 0 * b 2 - a 1 * b 0 * b 2 + a 2
      ^ 2 * b 0 ^ 2 + a 2 ^ 2 * b 0 * b 1 + a 2 ^ 2 * b 0 * b 3 + a 2 ^ 2 * b 0 + a 2 * a 3 * b 0 ^ 2 + a 2 * a 3 *
      b 0 * b 1 - a 2 * a 3 * b 0 * b 2 + a 2 * a 3 * b 0 * b 3 + a 2 * a 3 * b 0 + a 2 * b 0 ^ 2 + a 2 * b 0 * b 1
      + a 2 * b 0 * b 3 + a 2 * b 0 - a 3 ^ 2 * b 0 * b 2 - a 3 * b 0 * b 2

def h23_ce_0_1 (a b : Fin 4 → ℝ) : ℝ := - a 1 * b 0 * b 2 + a 1 * b 1 * b 2 + a 1 * b 2 ^ 2 + a 1 * b 2 * b 3 + a 1
      * b 2 - a 2 * b 0 * b 1 - 2 * a 2 * b 0 * b 2 - a 2 * b 0 * b 3 - a 2 * b 1 ^ 2 - a 2 * b 1 * b 2 - 2 * a 2 *
      b 1 * b 3 - a 2 * b 1 - a 2 * b 2 * b 3 - a 2 * b 3 ^ 2 - a 2 * b 3 - a 3 * b 0 * b 2 + a 3 * b 1 * b 2 + a 3
      * b 2 ^ 2 + a 3 * b 2 * b 3 + a 3 * b 2 + b 1 * b 2 + b 2 ^ 2 + b 2 * b 3 + b 2

def h23_ce_0_2 (a b : Fin 4 → ℝ) : ℝ := b 1 * b 2 + b 2 ^ 2 + b 2 * b 3 + b 2

theorem h23_ce_0 (a b : Fin 4 → ℝ) : ce_0 a b = a 0 ^ 0 * h23_ce_0_0 a b + a 0 ^ 1 * h23_ce_0_1 a b + a 0 ^ 2 *
      h23_ce_0_2 a b := by
  simp only [ce_0_eq, h23_ce_0_0, h23_ce_0_1, h23_ce_0_2]
  ring

def h23_cf_0_0 (a b : Fin 4 → ℝ) : ℝ := a 1 ^ 2 * b 0 * b 2 + a 1 ^ 2 * b 2 ^ 2 + a 1 ^ 2 * b 2 * b 3 + a 1 ^ 2 * b
      2 - a 1 * a 2 * b 0 ^ 2 - a 1 * a 2 * b 0 * b 1 - a 1 * a 2 * b 0 * b 2 - 2 * a 1 * a 2 * b 0 * b 3 - a 1 * a
      2 * b 0 - 2 * a 1 * a 2 * b 1 * b 2 - a 1 * a 2 * b 1 * b 3 - a 1 * a 2 * b 2 * b 3 - a 1 * a 2 * b 3 ^ 2 - a
      1 * a 2 * b 3 + a 1 * a 3 * b 0 * b 2 - a 1 * a 3 * b 1 * b 2 + a 1 * a 3 * b 2 ^ 2 + a 1 * a 3 * b 2 * b 3 +
      a 1 * a 3 * b 2 + a 1 * b 0 * b 2 + a 1 * b 2 ^ 2 + a 1 * b 2 * b 3 + a 1 * b 2 + a 2 ^ 2 * b 0 * b 1 + a 2 ^
      2 * b 1 ^ 2 + a 2 ^ 2 * b 1 * b 3 + a 2 ^ 2 * b 1 + a 2 * a 3 * b 0 * b 1 + a 2 * a 3 * b 1 ^ 2 - a 2 * a 3 *
      b 1 * b 2 + a 2 * a 3 * b 1 * b 3 + a 2 * a 3 * b 1 + a 2 * b 0 * b 1 + a 2 * b 1 ^ 2 + a 2 * b 1 * b 3 + a 2
      * b 1 - a 3 ^ 2 * b 1 * b 2 - a 3 * b 1 * b 2

def h23_cf_0_1 (a b : Fin 4 → ℝ) : ℝ := a 1 * b 0 * b 2 - a 1 * b 1 * b 2 + a 1 * b 2 ^ 2 + a 1 * b 2 * b 3 + a 1 *
      b 2 + a 2 * b 0 * b 1 + a 2 * b 1 ^ 2 - a 2 * b 1 * b 2 + a 2 * b 1 * b 3 + a 2 * b 1 - 2 * a 3 * b 1 * b 2 -
      b 1 * b 2

def h23_cf_0_2 (a b : Fin 4 → ℝ) : ℝ := - b 1 * b 2

theorem h23_cf_0 (a b : Fin 4 → ℝ) : cf_0 a b = a 0 ^ 0 * h23_cf_0_0 a b + a 0 ^ 1 * h23_cf_0_1 a b + a 0 ^ 2 *
      h23_cf_0_2 a b := by
  simp only [cf_0_eq, h23_cf_0_0, h23_cf_0_1, h23_cf_0_2]
  ring

def h23_cg_0_0 (a b : Fin 4 → ℝ) : ℝ := - a 1 ^ 2 * b 0 * b 3 - 2 * a 1 * a 2 * b 0 * b 3 + a 1 * a 3 * b 0 ^ 2 + a
      1 * a 3 * b 0 * b 1 + a 1 * a 3 * b 0 * b 2 - a 1 * a 3 * b 0 * b 3 + a 1 * a 3 * b 0 - a 1 * b 0 * b 3 - a 2
      ^ 2 * b 0 * b 3 + a 2 * a 3 * b 0 ^ 2 + a 2 * a 3 * b 0 * b 1 + a 2 * a 3 * b 0 * b 2 - a 2 * a 3 * b 0 * b 3
      + a 2 * a 3 * b 0 - a 2 * b 0 * b 3 + a 3 ^ 2 * b 0 ^ 2 + a 3 ^ 2 * b 0 * b 1 + a 3 ^ 2 * b 0 * b 2 + a 3 ^ 2
      * b 0 + a 3 * b 0 ^ 2 + a 3 * b 0 * b 1 + a 3 * b 0 * b 2 + a 3 * b 0

def h23_cg_0_1 (a b : Fin 4 → ℝ) : ℝ := - a 1 * b 0 * b 3 + a 1 * b 1 * b 3 + a 1 * b 2 * b 3 + a 1 * b 3 ^ 2 + a 1
      * b 3 - a 2 * b 0 * b 3 + a 2 * b 1 * b 3 + a 2 * b 2 * b 3 + a 2 * b 3 ^ 2 + a 2 * b 3 - a 3 * b 0 * b 1 - a
      3 * b 0 * b 2 - 2 * a 3 * b 0 * b 3 - a 3 * b 1 ^ 2 - 2 * a 3 * b 1 * b 2 - a 3 * b 1 * b 3 - a 3 * b 1 - a 3
      * b 2 ^ 2 - a 3 * b 2 * b 3 - a 3 * b 2 + b 1 * b 3 + b 2 * b 3 + b 3 ^ 2 + b 3

def h23_cg_0_2 (a b : Fin 4 → ℝ) : ℝ := b 1 * b 3 + b 2 * b 3 + b 3 ^ 2 + b 3

theorem h23_cg_0 (a b : Fin 4 → ℝ) : cg_0 a b = a 0 ^ 0 * h23_cg_0_0 a b + a 0 ^ 1 * h23_cg_0_1 a b + a 0 ^ 2 *
      h23_cg_0_2 a b := by
  simp only [cg_0_eq, h23_cg_0_0, h23_cg_0_1, h23_cg_0_2]
  ring

def h23_ch_0_0 (a b : Fin 4 → ℝ) : ℝ := a 1 ^ 2 * b 0 * b 3 + a 1 ^ 2 * b 2 * b 3 + a 1 ^ 2 * b 3 ^ 2 + a 1 ^ 2 * b
      3 + a 1 * a 2 * b 0 * b 3 - a 1 * a 2 * b 1 * b 3 + a 1 * a 2 * b 2 * b 3 + a 1 * a 2 * b 3 ^ 2 + a 1 * a 2 *
      b 3 - a 1 * a 3 * b 0 ^ 2 - a 1 * a 3 * b 0 * b 1 - 2 * a 1 * a 3 * b 0 * b 2 - a 1 * a 3 * b 0 * b 3 - a 1 *
      a 3 * b 0 - a 1 * a 3 * b 1 * b 2 - 2 * a 1 * a 3 * b 1 * b 3 - a 1 * a 3 * b 2 ^ 2 - a 1 * a 3 * b 2 * b 3 -
      a 1 * a 3 * b 2 + a 1 * b 0 * b 3 + a 1 * b 2 * b 3 + a 1 * b 3 ^ 2 + a 1 * b 3 - a 2 ^ 2 * b 1 * b 3 + a 2 *
      a 3 * b 0 * b 1 + a 2 * a 3 * b 1 ^ 2 + a 2 * a 3 * b 1 * b 2 - a 2 * a 3 * b 1 * b 3 + a 2 * a 3 * b 1 - a 2
      * b 1 * b 3 + a 3 ^ 2 * b 0 * b 1 + a 3 ^ 2 * b 1 ^ 2 + a 3 ^ 2 * b 1 * b 2 + a 3 ^ 2 * b 1 + a 3 * b 0 * b 1
      + a 3 * b 1 ^ 2 + a 3 * b 1 * b 2 + a 3 * b 1

def h23_ch_0_1 (a b : Fin 4 → ℝ) : ℝ := a 1 * b 0 * b 3 - a 1 * b 1 * b 3 + a 1 * b 2 * b 3 + a 1 * b 3 ^ 2 + a 1 *
      b 3 - 2 * a 2 * b 1 * b 3 + a 3 * b 0 * b 1 + a 3 * b 1 ^ 2 + a 3 * b 1 * b 2 - a 3 * b 1 * b 3 + a 3 * b 1 -
      b 1 * b 3

def h23_ch_0_2 (a b : Fin 4 → ℝ) : ℝ := - b 1 * b 3

theorem h23_ch_0 (a b : Fin 4 → ℝ) : ch_0 a b = a 0 ^ 0 * h23_ch_0_0 a b + a 0 ^ 1 * h23_ch_0_1 a b + a 0 ^ 2 *
      h23_ch_0_2 a b := by
  simp only [ch_0_eq, h23_ch_0_0, h23_ch_0_1, h23_ch_0_2]
  ring

def h23_cn_0_0 (a b : Fin 4 → ℝ) : ℝ := a 1 ^ 2 * b 2 ^ 2 + 2 * a 1 ^ 2 * b 2 * b 3 + a 1 ^ 2 * b 2 + a 1 ^ 2 * b 3
      ^ 2 + a 1 ^ 2 * b 3 - 2 * a 1 * a 2 * b 0 * b 2 - 2 * a 1 * a 2 * b 0 * b 3 - 2 * a 1 * a 2 * b 1 * b 2 - 2 *
      a 1 * a 2 * b 1 * b 3 - 2 * a 1 * a 3 * b 0 * b 2 - 2 * a 1 * a 3 * b 0 * b 3 - 2 * a 1 * a 3 * b 1 * b 2 - 2
      * a 1 * a 3 * b 1 * b 3 + a 1 * b 2 ^ 2 + 2 * a 1 * b 2 * b 3 + a 1 * b 2 + a 1 * b 3 ^ 2 + a 1 * b 3 + a 2 ^
      2 * b 0 ^ 2 + 2 * a 2 ^ 2 * b 0 * b 1 + a 2 ^ 2 * b 0 + a 2 ^ 2 * b 1 ^ 2 + a 2 ^ 2 * b 1 + 2 * a 2 * a 3 * b
      0 ^ 2 + 4 * a 2 * a 3 * b 0 * b 1 + 2 * a 2 * a 3 * b 0 + 2 * a 2 * a 3 * b 1 ^ 2 + 2 * a 2 * a 3 * b 1 + a 2
      * b 0 ^ 2 + 2 * a 2 * b 0 * b 1 + a 2 * b 0 + a 2 * b 1 ^ 2 + a 2 * b 1 + a 3 ^ 2 * b 0 ^ 2 + 2 * a 3 ^ 2 * b
      0 * b 1 + a 3 ^ 2 * b 0 + a 3 ^ 2 * b 1 ^ 2 + a 3 ^ 2 * b 1 + a 3 * b 0 ^ 2 + 2 * a 3 * b 0 * b 1 + a 3 * b 0
      + a 3 * b 1 ^ 2 + a 3 * b 1

def h23_cn_0_1 (a b : Fin 4 → ℝ) : ℝ := 2 * a 1 * b 2 ^ 2 + 4 * a 1 * b 2 * b 3 + 2 * a 1 * b 2 + 2 * a 1 * b 3 ^ 2
      + 2 * a 1 * b 3 - 2 * a 2 * b 0 * b 2 - 2 * a 2 * b 0 * b 3 - 2 * a 2 * b 1 * b 2 - 2 * a 2 * b 1 * b 3 - 2 *
      a 3 * b 0 * b 2 - 2 * a 3 * b 0 * b 3 - 2 * a 3 * b 1 * b 2 - 2 * a 3 * b 1 * b 3 + b 2 ^ 2 + 2 * b 2 * b 3 +
      b 2 + b 3 ^ 2 + b 3

def h23_cn_0_2 (a b : Fin 4 → ℝ) : ℝ := b 2 ^ 2 + 2 * b 2 * b 3 + b 2 + b 3 ^ 2 + b 3

theorem h23_cn_0 (a b : Fin 4 → ℝ) : cn_0 a b = a 0 ^ 0 * h23_cn_0_0 a b + a 0 ^ 1 * h23_cn_0_1 a b + a 0 ^ 2 *
      h23_cn_0_2 a b := by
  simp only [cn_0_eq, h23_cn_0_0, h23_cn_0_1, h23_cn_0_2]
  ring

def h23_cp_0_0 (a b : Fin 4 → ℝ) : ℝ := a 1 ^ 2 * b 0 ^ 2 + a 1 ^ 2 * b 0 * b 2 + a 1 ^ 2 * b 0 * b 3 + a 1 ^ 2 * b
      0 + a 1 * a 2 * b 0 ^ 2 - a 1 * a 2 * b 0 * b 1 + a 1 * a 2 * b 0 * b 2 + a 1 * a 2 * b 0 * b 3 + a 1 * a 2 *
      b 0 + a 1 * a 3 * b 0 ^ 2 - a 1 * a 3 * b 0 * b 1 + a 1 * a 3 * b 0 * b 2 + a 1 * a 3 * b 0 * b 3 + a 1 * a 3
      * b 0 + a 1 * b 0 ^ 2 + a 1 * b 0 * b 2 + a 1 * b 0 * b 3 + a 1 * b 0 - a 2 ^ 2 * b 0 * b 1 - 2 * a 2 * a 3 *
      b 0 * b 1 - a 2 * b 0 * b 1 - a 3 ^ 2 * b 0 * b 1 - a 3 * b 0 * b 1

def h23_cp_0_1 (a b : Fin 4 → ℝ) : ℝ := - 2 * a 1 * b 0 * b 1 - a 1 * b 0 * b 2 - a 1 * b 0 * b 3 - a 1 * b 1 * b 2
      - a 1 * b 1 * b 3 - a 1 * b 2 ^ 2 - 2 * a 1 * b 2 * b 3 - a 1 * b 2 - a 1 * b 3 ^ 2 - a 1 * b 3 - a 2 * b 0 *
      b 1 + a 2 * b 1 ^ 2 + a 2 * b 1 * b 2 + a 2 * b 1 * b 3 + a 2 * b 1 - a 3 * b 0 * b 1 + a 3 * b 1 ^ 2 + a 3 *
      b 1 * b 2 + a 3 * b 1 * b 3 + a 3 * b 1 + b 1 ^ 2 + b 1 * b 2 + b 1 * b 3 + b 1

def h23_cp_0_2 (a b : Fin 4 → ℝ) : ℝ := b 1 ^ 2 + b 1 * b 2 + b 1 * b 3 + b 1

theorem h23_cp_0 (a b : Fin 4 → ℝ) : cp_0 a b = a 0 ^ 0 * h23_cp_0_0 a b + a 0 ^ 1 * h23_cp_0_1 a b + a 0 ^ 2 *
      h23_cp_0_2 a b := by
  simp only [cp_0_eq, h23_cp_0_0, h23_cp_0_1, h23_cp_0_2]
  ring

def h23_cq_0_0 (a b : Fin 4 → ℝ) : ℝ := - a 1 ^ 2 * b 2 * b 3 + a 1 * a 2 * b 0 * b 3 + a 1 * a 2 * b 1 * b 3 - a 1
      * a 2 * b 2 * b 3 + a 1 * a 2 * b 3 ^ 2 + a 1 * a 2 * b 3 + a 1 * a 3 * b 0 * b 2 + a 1 * a 3 * b 1 * b 2 + a
      1 * a 3 * b 2 ^ 2 - a 1 * a 3 * b 2 * b 3 + a 1 * a 3 * b 2 - a 1 * b 2 * b 3 + a 2 ^ 2 * b 0 * b 3 + a 2 ^ 2
      * b 1 * b 3 + a 2 ^ 2 * b 3 ^ 2 + a 2 ^ 2 * b 3 - a 2 * a 3 * b 0 ^ 2 - 2 * a 2 * a 3 * b 0 * b 1 - a 2 * a 3
      * b 0 * b 2 - a 2 * a 3 * b 0 * b 3 - a 2 * a 3 * b 0 - a 2 * a 3 * b 1 ^ 2 - a 2 * a 3 * b 1 * b 2 - a 2 * a
      3 * b 1 * b 3 - a 2 * a 3 * b 1 - 2 * a 2 * a 3 * b 2 * b 3 + a 2 * b 0 * b 3 + a 2 * b 1 * b 3 + a 2 * b 3 ^
      2 + a 2 * b 3 + a 3 ^ 2 * b 0 * b 2 + a 3 ^ 2 * b 1 * b 2 + a 3 ^ 2 * b 2 ^ 2 + a 3 ^ 2 * b 2 + a 3 * b 0 * b
      2 + a 3 * b 1 * b 2 + a 3 * b 2 ^ 2 + a 3 * b 2

def h23_cq_0_1 (a b : Fin 4 → ℝ) : ℝ := - 2 * a 1 * b 2 * b 3 + a 2 * b 0 * b 3 + a 2 * b 1 * b 3 - a 2 * b 2 * b 3
      + a 2 * b 3 ^ 2 + a 2 * b 3 + a 3 * b 0 * b 2 + a 3 * b 1 * b 2 + a 3 * b 2 ^ 2 - a 3 * b 2 * b 3 + a 3 * b 2
      - b 2 * b 3

def h23_cq_0_2 (a b : Fin 4 → ℝ) : ℝ := - b 2 * b 3

theorem h23_cq_0 (a b : Fin 4 → ℝ) : cq_0 a b = a 0 ^ 0 * h23_cq_0_0 a b + a 0 ^ 1 * h23_cq_0_1 a b + a 0 ^ 2 *
      h23_cq_0_2 a b := by
  simp only [cq_0_eq, h23_cq_0_0, h23_cq_0_1, h23_cq_0_2]
  ring

def h23_cu_0_0 (a b : Fin 4 → ℝ) : ℝ := a 1 ^ 2 * a 3 * b 0 ^ 2 + a 1 ^ 2 * a 3 * b 0 + a 1 ^ 2 * b 0 ^ 2 * b 3 + a
      1 ^ 2 * b 0 * b 3 ^ 2 + a 1 ^ 2 * b 0 * b 3 + 2 * a 1 * a 2 * a 3 * b 0 ^ 2 + 2 * a 1 * a 2 * a 3 * b 0 + 2 *
      a 1 * a 2 * b 0 ^ 2 * b 3 + 2 * a 1 * a 2 * b 0 * b 3 ^ 2 + 2 * a 1 * a 2 * b 0 * b 3 + a 1 * a 3 ^ 2 * b 0 ^
      2 + a 1 * a 3 ^ 2 * b 0 + a 1 * a 3 * b 0 ^ 2 - 2 * a 1 * a 3 * b 0 * b 1 * b 3 + a 1 * a 3 * b 0 * b 1 - 2 *
      a 1 * a 3 * b 0 * b 2 * b 3 + a 1 * a 3 * b 0 * b 2 + a 1 * a 3 * b 0 * b 3 + a 1 * a 3 * b 0 + a 1 * b 0 ^ 2
      * b 3 + a 1 * b 0 * b 3 ^ 2 + a 1 * b 0 * b 3 + a 2 ^ 2 * a 3 * b 0 ^ 2 + a 2 ^ 2 * a 3 * b 0 + a 2 ^ 2 * b 0
      ^ 2 * b 3 + a 2 ^ 2 * b 0 * b 3 ^ 2 + a 2 ^ 2 * b 0 * b 3 + a 2 * a 3 ^ 2 * b 0 ^ 2 + a 2 * a 3 ^ 2 * b 0 + a
      2 * a 3 * b 0 ^ 2 - 2 * a 2 * a 3 * b 0 * b 1 * b 3 + a 2 * a 3 * b 0 * b 1 - 2 * a 2 * a 3 * b 0 * b 2 * b 3
      + a 2 * a 3 * b 0 * b 2 + a 2 * a 3 * b 0 * b 3 + a 2 * a 3 * b 0 + a 2 * b 0 ^ 2 * b 3 + a 2 * b 0 * b 3 ^ 2
      + a 2 * b 0 * b 3 + a 3 ^ 2 * b 0 ^ 2 * b 1 + a 3 ^ 2 * b 0 ^ 2 * b 2 + a 3 ^ 2 * b 0 * b 1 ^ 2 + 2 * a 3 ^ 2
      * b 0 * b 1 * b 2 + a 3 ^ 2 * b 0 * b 1 + a 3 ^ 2 * b 0 * b 2 ^ 2 + a 3 ^ 2 * b 0 * b 2 + a 3 * b 0 ^ 2 * b 1
      + a 3 * b 0 ^ 2 * b 2 + a 3 * b 0 * b 1 ^ 2 + 2 * a 3 * b 0 * b 1 * b 2 + a 3 * b 0 * b 1 + a 3 * b 0 * b 2 ^
      2 + a 3 * b 0 * b 2

def h23_cu_0_1 (a b : Fin 4 → ℝ) : ℝ := a 1 ^ 2 * b 3 ^ 2 + a 1 ^ 2 * b 3 + 2 * a 1 * a 2 * b 3 ^ 2 + 2 * a 1 * a 2
      * b 3 - 2 * a 1 * a 3 * b 0 * b 1 - 2 * a 1 * a 3 * b 0 * b 2 - 2 * a 1 * a 3 * b 0 * b 3 - 2 * a 1 * a 3 * b
      1 * b 3 - 2 * a 1 * a 3 * b 2 * b 3 - 2 * a 1 * b 0 * b 1 * b 3 - 2 * a 1 * b 0 * b 2 * b 3 + a 1 * b 0 * b 3
      + a 1 * b 1 * b 3 + a 1 * b 2 * b 3 + a 1 * b 3 ^ 2 + a 1 * b 3 + a 2 ^ 2 * b 3 ^ 2 + a 2 ^ 2 * b 3 - 2 * a 2
      * a 3 * b 0 * b 1 - 2 * a 2 * a 3 * b 0 * b 2 - 2 * a 2 * a 3 * b 0 * b 3 - 2 * a 2 * a 3 * b 1 * b 3 - 2 * a
      2 * a 3 * b 2 * b 3 - 2 * a 2 * b 0 * b 1 * b 3 - 2 * a 2 * b 0 * b 2 * b 3 + a 2 * b 0 * b 3 + a 2 * b 1 * b
      3 + a 2 * b 2 * b 3 + a 2 * b 3 ^ 2 + a 2 * b 3 + a 3 ^ 2 * b 1 ^ 2 + 2 * a 3 ^ 2 * b 1 * b 2 + a 3 ^ 2 * b 1
      + a 3 ^ 2 * b 2 ^ 2 + a 3 ^ 2 * b 2 - 2 * a 3 * b 0 * b 1 * b 3 + a 3 * b 0 * b 1 - 2 * a 3 * b 0 * b 2 * b 3
      + a 3 * b 0 * b 2 + a 3 * b 1 ^ 2 + 2 * a 3 * b 1 * b 2 + a 3 * b 1 * b 3 + a 3 * b 1 + a 3 * b 2 ^ 2 + a 3 *
      b 2 * b 3 + a 3 * b 2 + b 1 ^ 2 * b 3 + 2 * b 1 * b 2 * b 3 + b 1 * b 3 ^ 2 + b 1 * b 3 + b 2 ^ 2 * b 3 + b 2
      * b 3 ^ 2 + b 2 * b 3

def h23_cu_0_2 (a b : Fin 4 → ℝ) : ℝ := a 1 * b 3 ^ 2 + a 1 * b 3 + a 2 * b 3 ^ 2 + a 2 * b 3 + a 3 * b 1 ^ 2 + 2 *
      a 3 * b 1 * b 2 + a 3 * b 1 + a 3 * b 2 ^ 2 + a 3 * b 2 + b 1 ^ 2 * b 3 + 2 * b 1 * b 2 * b 3 + b 1 * b 3 ^ 2
      + b 1 * b 3 + b 2 ^ 2 * b 3 + b 2 * b 3 ^ 2 + b 2 * b 3

theorem h23_cu_0 (a b : Fin 4 → ℝ) : cu_0 a b = a 0 ^ 0 * h23_cu_0_0 a b + a 0 ^ 1 * h23_cu_0_1 a b + a 0 ^ 2 *
      h23_cu_0_2 a b := by
  simp only [cu_0_eq, h23_cu_0_0, h23_cu_0_1, h23_cu_0_2]
  ring

def h23_cx_0_0 (a b : Fin 4 → ℝ) : ℝ := a 1 ^ 2 * a 2 * b 0 ^ 2 + a 1 ^ 2 * a 2 * b 0 + a 1 ^ 2 * a 3 * b 0 ^ 2 + a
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

def h23_cx_0_1 (a b : Fin 4 → ℝ) : ℝ := a 1 ^ 2 * b 2 ^ 2 + 2 * a 1 ^ 2 * b 2 * b 3 + a 1 ^ 2 * b 2 + a 1 ^ 2 * b 3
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

def h23_cx_0_2 (a b : Fin 4 → ℝ) : ℝ := a 1 * b 2 ^ 2 + 2 * a 1 * b 2 * b 3 + a 1 * b 2 + a 1 * b 3 ^ 2 + a 1 * b 3
      + a 2 * b 1 ^ 2 + a 2 * b 1 + a 3 * b 1 ^ 2 + a 3 * b 1 + b 1 ^ 2 * b 2 + b 1 ^ 2 * b 3 + b 1 * b 2 ^ 2 + 2 *
      b 1 * b 2 * b 3 + b 1 * b 2 + b 1 * b 3 ^ 2 + b 1 * b 3

theorem h23_cx_0 (a b : Fin 4 → ℝ) : cx_0 a b = a 0 ^ 0 * h23_cx_0_0 a b + a 0 ^ 1 * h23_cx_0_1 a b + a 0 ^ 2 *
      h23_cx_0_2 a b := by
  simp only [cx_0_eq, h23_cx_0_0, h23_cx_0_1, h23_cx_0_2]
  ring

def h23_cy_0_0 (a b : Fin 4 → ℝ) : ℝ := a 1 ^ 2 * a 2 * b 3 ^ 2 + a 1 ^ 2 * a 2 * b 3 + a 1 ^ 2 * a 3 * b 2 ^ 2 + a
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

def h23_cy_0_1 (a b : Fin 4 → ℝ) : ℝ := 2 * a 1 * a 2 * b 3 ^ 2 + 2 * a 1 * a 2 * b 3 + 2 * a 1 * a 3 * b 2 ^ 2 + 2
      * a 1 * a 3 * b 2 + 2 * a 1 * b 2 ^ 2 * b 3 + 2 * a 1 * b 2 * b 3 ^ 2 + 2 * a 1 * b 2 * b 3 + a 2 ^ 2 * b 3 ^
      2 + a 2 ^ 2 * b 3 - 2 * a 2 * a 3 * b 0 * b 2 - 2 * a 2 * a 3 * b 0 * b 3 - 2 * a 2 * a 3 * b 1 * b 2 - 2 * a
      2 * a 3 * b 1 * b 3 - 2 * a 2 * a 3 * b 2 * b 3 - 2 * a 2 * b 0 * b 2 * b 3 + a 2 * b 0 * b 3 - 2 * a 2 * b 1
      * b 2 * b 3 + a 2 * b 1 * b 3 + a 2 * b 2 * b 3 + a 2 * b 3 ^ 2 + a 2 * b 3 + a 3 ^ 2 * b 2 ^ 2 + a 3 ^ 2 * b
      2 - 2 * a 3 * b 0 * b 2 * b 3 + a 3 * b 0 * b 2 - 2 * a 3 * b 1 * b 2 * b 3 + a 3 * b 1 * b 2 + a 3 * b 2 ^ 2
      + a 3 * b 2 * b 3 + a 3 * b 2 + b 2 ^ 2 * b 3 + b 2 * b 3 ^ 2 + b 2 * b 3

def h23_cy_0_2 (a b : Fin 4 → ℝ) : ℝ := a 2 * b 3 ^ 2 + a 2 * b 3 + a 3 * b 2 ^ 2 + a 3 * b 2 + b 2 ^ 2 * b 3 + b 2
      * b 3 ^ 2 + b 2 * b 3

theorem h23_cy_0 (a b : Fin 4 → ℝ) : cy_0 a b = a 0 ^ 0 * h23_cy_0_0 a b + a 0 ^ 1 * h23_cy_0_1 a b + a 0 ^ 2 *
      h23_cy_0_2 a b := by
  simp only [cy_0_eq, h23_cy_0_0, h23_cy_0_1, h23_cy_0_2]
  ring

def h23_R0 (t s : ℝ) (a b : Fin 4 → ℝ) : ℝ := 2 * t ^ 3 * a 1 * a 2 * b 0 ^ 2 * b 3 ^ 2 + 2 * t ^ 3 * a 1 * a 2 * b
      0 ^ 2 * b 3 + 2 * t ^ 3 * a 1 * a 2 * b 0 * b 3 ^ 2 + 2 * t ^ 3 * a 1 * a 2 * b 0 * b 3 - 2 * t ^ 3 * a 1 * a
      3 * b 0 ^ 2 * b 2 * b 3 - 2 * t ^ 3 * a 1 * a 3 * b 0 * b 2 * b 3 - 2 * t ^ 2 * s * a 1 * a 2 * a 3 * b 0 ^ 2
      * b 3 - 2 * t ^ 2 * s * a 1 * a 2 * a 3 * b 0 * b 3 + 2 * t ^ 2 * s * a 1 * a 2 * b 0 ^ 2 * b 3 ^ 2 + 2 * t ^
      2 * s * a 1 * a 2 * b 0 ^ 2 * b 3 + 2 * t ^ 2 * s * a 1 * a 2 * b 0 * b 3 ^ 2 + 2 * t ^ 2 * s * a 1 * a 2 * b
      0 * b 3 + 2 * t ^ 2 * s * a 1 * a 3 ^ 2 * b 0 ^ 2 * b 2 + 2 * t ^ 2 * s * a 1 * a 3 ^ 2 * b 0 * b 2 - 2 * t ^
      2 * s * a 1 * a 3 * b 0 ^ 2 * b 2 * b 3 + 2 * t ^ 2 * s * a 1 * a 3 * b 0 ^ 2 * b 2 - 2 * t ^ 2 * s * a 1 * a
      3 * b 0 * b 2 * b 3 + 2 * t ^ 2 * s * a 1 * a 3 * b 0 * b 2 - 4 * t ^ 2 * a 1 * a 2 * b 0 ^ 2 * b 3 ^ 2 - 4 *
      t ^ 2 * a 1 * a 2 * b 0 ^ 2 * b 3 - 4 * t ^ 2 * a 1 * a 2 * b 0 * b 3 ^ 2 - 4 * t ^ 2 * a 1 * a 2 * b 0 * b 3
      + 4 * t ^ 2 * a 1 * a 3 * b 0 ^ 2 * b 2 * b 3 + 4 * t ^ 2 * a 1 * a 3 * b 0 * b 2 * b 3 - 2 * t * s ^ 2 * a 1
      * a 2 * a 3 * b 0 ^ 2 * b 3 - 2 * t * s ^ 2 * a 1 * a 2 * a 3 * b 0 * b 3 + 2 * t * s ^ 2 * a 1 * a 3 ^ 2 * b
      0 ^ 2 * b 2 + 2 * t * s ^ 2 * a 1 * a 3 ^ 2 * b 0 * b 2 + 2 * t * s ^ 2 * a 1 * a 3 * b 0 ^ 2 * b 2 + 2 * t *
      s ^ 2 * a 1 * a 3 * b 0 * b 2 + 2 * t * s * a 1 * a 2 * a 3 * b 0 ^ 2 * b 3 + 2 * t * s * a 1 * a 2 * a 3 * b
      0 * b 3 - 2 * t * s * a 1 * a 2 * b 0 ^ 2 * b 3 ^ 2 - 2 * t * s * a 1 * a 2 * b 0 ^ 2 * b 3 - 2 * t * s * a 1
      * a 2 * b 0 * b 3 ^ 2 - 2 * t * s * a 1 * a 2 * b 0 * b 3 - 2 * t * s * a 1 * a 3 ^ 2 * b 0 ^ 2 * b 2 - 2 * t
      * s * a 1 * a 3 ^ 2 * b 0 * b 2 + 2 * t * s * a 1 * a 3 * b 0 ^ 2 * b 2 * b 3 - 2 * t * s * a 1 * a 3 * b 0 ^
      2 * b 2 + 2 * t * s * a 1 * a 3 * b 0 * b 2 * b 3 - 2 * t * s * a 1 * a 3 * b 0 * b 2 + 2 * t * a 1 * a 2 * b
      0 ^ 2 * b 3 ^ 2 + 2 * t * a 1 * a 2 * b 0 ^ 2 * b 3 + 2 * t * a 1 * a 2 * b 0 * b 3 ^ 2 + 2 * t * a 1 * a 2 *
      b 0 * b 3 - 2 * t * a 1 * a 3 * b 0 ^ 2 * b 2 * b 3 - 2 * t * a 1 * a 3 * b 0 * b 2 * b 3

theorem h23_L0 (a b : Fin 4 → ℝ) : h23_ca_0_0 a b * h23_cx_0_0 a b + h23_cd_0_0 a b * h23_cy_0_0 a b + h23_cf_0_0 a
      b * h23_cg_0_0 a b + h23_cp_0_0 a b * h23_cq_0_0 a b - h23_ce_0_0 a b * h23_ch_0_0 a b - h23_cn_0_0 a b *
      h23_cu_0_0 a b = h23_R0 (1 + a 1 + a 2 + a 3) (1 + tot b) a b := by
  simp only [h23_R0, tot, h23_ca_0_0, h23_cd_0_0, h23_ce_0_0, h23_cf_0_0, h23_cg_0_0, h23_ch_0_0, h23_cn_0_0,
      h23_cp_0_0, h23_cq_0_0, h23_cu_0_0, h23_cx_0_0, h23_cy_0_0]
  ring

def h23_R1 (t s : ℝ) (a b : Fin 4 → ℝ) : ℝ := - 2 * t ^ 3 * a 2 * b 0 * b 1 * b 3 ^ 2 - 2 * t ^ 3 * a 2 * b 0 * b 1
      * b 3 + 2 * t ^ 3 * a 3 * b 0 * b 1 * b 2 * b 3 - 2 * t ^ 2 * s * a 1 * a 2 * b 0 * b 3 ^ 2 - 2 * t ^ 2 * s *
      a 1 * a 2 * b 0 * b 3 + 2 * t ^ 2 * s * a 1 * a 3 * b 0 * b 2 * b 3 + 2 * t ^ 2 * s * a 2 * a 3 * b 0 * b 1 *
      b 3 - 2 * t ^ 2 * s * a 2 * b 0 * b 1 * b 3 ^ 2 - 2 * t ^ 2 * s * a 2 * b 0 * b 1 * b 3 + 2 * t ^ 2 * s * a 2
      * b 1 * b 3 ^ 2 + 2 * t ^ 2 * s * a 2 * b 1 * b 3 - 2 * t ^ 2 * s * a 3 ^ 2 * b 0 * b 1 * b 2 + 2 * t ^ 2 * s
      * a 3 * b 0 * b 1 * b 2 * b 3 - 2 * t ^ 2 * s * a 3 * b 0 * b 1 * b 2 - 2 * t ^ 2 * s * a 3 * b 1 * b 2 * b 3
      + 6 * t ^ 2 * a 1 * a 2 * b 0 ^ 2 * b 3 ^ 2 + 6 * t ^ 2 * a 1 * a 2 * b 0 ^ 2 * b 3 + 6 * t ^ 2 * a 1 * a 2 *
      b 0 * b 3 ^ 2 + 6 * t ^ 2 * a 1 * a 2 * b 0 * b 3 - 6 * t ^ 2 * a 1 * a 3 * b 0 ^ 2 * b 2 * b 3 - 6 * t ^ 2 *
      a 1 * a 3 * b 0 * b 2 * b 3 + 4 * t ^ 2 * a 2 * b 0 * b 1 * b 3 ^ 2 + 4 * t ^ 2 * a 2 * b 0 * b 1 * b 3 - 4 *
      t ^ 2 * a 3 * b 0 * b 1 * b 2 * b 3 + 2 * t * s ^ 2 * a 1 * a 2 * a 3 * b 0 * b 3 - 2 * t * s ^ 2 * a 1 * a 2
      * b 0 * b 3 ^ 2 - 2 * t * s ^ 2 * a 1 * a 2 * b 0 * b 3 - 2 * t * s ^ 2 * a 1 * a 3 ^ 2 * b 0 * b 2 + 2 * t *
      s ^ 2 * a 1 * a 3 * b 0 * b 2 * b 3 - 2 * t * s ^ 2 * a 1 * a 3 * b 0 * b 2 + 2 * t * s ^ 2 * a 2 * a 3 * b 0
      * b 1 * b 3 - 2 * t * s ^ 2 * a 2 * a 3 * b 1 * b 3 + 2 * t * s ^ 2 * a 2 * b 1 * b 3 ^ 2 + 2 * t * s ^ 2 * a
      2 * b 1 * b 3 - 2 * t * s ^ 2 * a 3 ^ 2 * b 0 * b 1 * b 2 + 2 * t * s ^ 2 * a 3 ^ 2 * b 1 * b 2 - 2 * t * s ^
      2 * a 3 * b 0 * b 1 * b 2 - 2 * t * s ^ 2 * a 3 * b 1 * b 2 * b 3 + 2 * t * s ^ 2 * a 3 * b 1 * b 2 - 4 * t *
      s * a 1 * a 2 * a 3 * b 0 ^ 2 * b 3 - 6 * t * s * a 1 * a 2 * a 3 * b 0 * b 3 + 4 * t * s * a 1 * a 2 * b 0 ^
      2 * b 3 ^ 2 + 4 * t * s * a 1 * a 2 * b 0 ^ 2 * b 3 + 6 * t * s * a 1 * a 2 * b 0 * b 3 ^ 2 + 6 * t * s * a 1
      * a 2 * b 0 * b 3 + 4 * t * s * a 1 * a 3 ^ 2 * b 0 ^ 2 * b 2 + 6 * t * s * a 1 * a 3 ^ 2 * b 0 * b 2 - 4 * t
      * s * a 1 * a 3 * b 0 ^ 2 * b 2 * b 3 + 4 * t * s * a 1 * a 3 * b 0 ^ 2 * b 2 - 6 * t * s * a 1 * a 3 * b 0 *
      b 2 * b 3 + 6 * t * s * a 1 * a 3 * b 0 * b 2 - 2 * t * s * a 2 * a 3 * b 0 * b 1 * b 3 + 2 * t * s * a 2 * a
      3 * b 1 * b 3 + 2 * t * s * a 2 * b 0 * b 1 * b 3 ^ 2 + 2 * t * s * a 2 * b 0 * b 1 * b 3 - 2 * t * s * a 2 *
      b 1 * b 3 ^ 2 - 2 * t * s * a 2 * b 1 * b 3 + 2 * t * s * a 3 ^ 2 * b 0 * b 1 * b 2 - 2 * t * s * a 3 ^ 2 * b
      1 * b 2 - 2 * t * s * a 3 * b 0 * b 1 * b 2 * b 3 + 2 * t * s * a 3 * b 0 * b 1 * b 2 + 2 * t * s * a 3 * b 1
      * b 2 * b 3 - 2 * t * s * a 3 * b 1 * b 2 - 8 * t * a 1 * a 2 * b 0 ^ 2 * b 3 ^ 2 - 8 * t * a 1 * a 2 * b 0 ^
      2 * b 3 - 8 * t * a 1 * a 2 * b 0 * b 3 ^ 2 - 8 * t * a 1 * a 2 * b 0 * b 3 + 8 * t * a 1 * a 3 * b 0 ^ 2 * b
      2 * b 3 + 8 * t * a 1 * a 3 * b 0 * b 2 * b 3 - 2 * t * a 2 * b 0 * b 1 * b 3 ^ 2 - 2 * t * a 2 * b 0 * b 1 *
      b 3 + 2 * t * a 3 * b 0 * b 1 * b 2 * b 3 + 2 * s ^ 3 * a 1 * a 2 * a 3 * b 0 * b 3 - 2 * s ^ 3 * a 1 * a 3 ^
      2 * b 0 * b 2 - 2 * s ^ 3 * a 1 * a 3 * b 0 * b 2 - 2 * s ^ 3 * a 2 * a 3 * b 1 * b 3 + 2 * s ^ 3 * a 3 ^ 2 *
      b 1 * b 2 + 2 * s ^ 3 * a 3 * b 1 * b 2 - 2 * s ^ 2 * a 1 * a 2 * a 3 * b 0 ^ 2 * b 3 - 6 * s ^ 2 * a 1 * a 2
      * a 3 * b 0 * b 3 + 2 * s ^ 2 * a 1 * a 3 ^ 2 * b 0 ^ 2 * b 2 + 6 * s ^ 2 * a 1 * a 3 ^ 2 * b 0 * b 2 + 2 * s
      ^ 2 * a 1 * a 3 * b 0 ^ 2 * b 2 + 6 * s ^ 2 * a 1 * a 3 * b 0 * b 2 + 4 * s ^ 2 * a 2 * a 3 * b 1 * b 3 - 4 *
      s ^ 2 * a 3 ^ 2 * b 1 * b 2 - 4 * s ^ 2 * a 3 * b 1 * b 2 + 2 * s * a 1 * a 2 * a 3 * b 0 ^ 2 * b 3 + 4 * s *
      a 1 * a 2 * a 3 * b 0 * b 3 - 2 * s * a 1 * a 2 * b 0 ^ 2 * b 3 ^ 2 - 2 * s * a 1 * a 2 * b 0 ^ 2 * b 3 - 2 *
      s * a 1 * a 2 * b 0 * b 3 ^ 2 - 2 * s * a 1 * a 2 * b 0 * b 3 - 2 * s * a 1 * a 3 ^ 2 * b 0 ^ 2 * b 2 - 4 * s
      * a 1 * a 3 ^ 2 * b 0 * b 2 + 2 * s * a 1 * a 3 * b 0 ^ 2 * b 2 * b 3 - 2 * s * a 1 * a 3 * b 0 ^ 2 * b 2 + 2
      * s * a 1 * a 3 * b 0 * b 2 * b 3 - 4 * s * a 1 * a 3 * b 0 * b 2 - 2 * s * a 2 * a 3 * b 1 * b 3 + 2 * s * a
      3 ^ 2 * b 1 * b 2 + 2 * s * a 3 * b 1 * b 2 + 2 * a 1 * a 2 * b 0 ^ 2 * b 3 ^ 2 + 2 * a 1 * a 2 * b 0 ^ 2 * b
      3 + 2 * a 1 * a 2 * b 0 * b 3 ^ 2 + 2 * a 1 * a 2 * b 0 * b 3 - 2 * a 1 * a 3 * b 0 ^ 2 * b 2 * b 3 - 2 * a 1
      * a 3 * b 0 * b 2 * b 3

theorem h23_L1 (a b : Fin 4 → ℝ) : h23_ca_0_0 a b * h23_cx_0_1 a b + h23_ca_0_1 a b * h23_cx_0_0 a b + h23_cd_0_0 a
      b * h23_cy_0_1 a b + h23_cd_0_1 a b * h23_cy_0_0 a b + h23_cf_0_0 a b * h23_cg_0_1 a b + h23_cf_0_1 a b *
      h23_cg_0_0 a b + h23_cp_0_0 a b * h23_cq_0_1 a b + h23_cp_0_1 a b * h23_cq_0_0 a b - h23_ce_0_0 a b *
      h23_ch_0_1 a b - h23_ce_0_1 a b * h23_ch_0_0 a b - h23_cn_0_0 a b * h23_cu_0_1 a b - h23_cn_0_1 a b *
      h23_cu_0_0 a b = h23_R1 (1 + a 1 + a 2 + a 3) (1 + tot b) a b := by
  simp only [h23_R1, tot, h23_ca_0_0, h23_ca_0_1, h23_cd_0_0, h23_cd_0_1, h23_ce_0_0, h23_ce_0_1, h23_cf_0_0,
      h23_cf_0_1, h23_cg_0_0, h23_cg_0_1, h23_ch_0_0, h23_ch_0_1, h23_cn_0_0, h23_cn_0_1, h23_cp_0_0, h23_cp_0_1,
      h23_cq_0_0, h23_cq_0_1, h23_cu_0_0, h23_cu_0_1, h23_cx_0_0, h23_cx_0_1, h23_cy_0_0, h23_cy_0_1]
  ring

def h23_R2 (t s : ℝ) (a b : Fin 4 → ℝ) : ℝ := 2 * t ^ 2 * s * a 2 * b 1 * b 3 ^ 2 + 2 * t ^ 2 * s * a 2 * b 1 * b 3
      - 2 * t ^ 2 * s * a 3 * b 1 * b 2 * b 3 - 6 * t ^ 2 * a 2 * b 0 * b 1 * b 3 ^ 2 - 6 * t ^ 2 * a 2 * b 0 * b 1
      * b 3 + 6 * t ^ 2 * a 3 * b 0 * b 1 * b 2 * b 3 - 2 * t * s ^ 2 * a 2 * a 3 * b 1 * b 3 + 2 * t * s ^ 2 * a 2
      * b 1 * b 3 ^ 2 + 2 * t * s ^ 2 * a 2 * b 1 * b 3 + 2 * t * s ^ 2 * a 3 ^ 2 * b 1 * b 2 - 2 * t * s ^ 2 * a 3
      * b 1 * b 2 * b 3 + 2 * t * s ^ 2 * a 3 * b 1 * b 2 - 4 * t * s * a 1 * a 2 * b 0 * b 3 ^ 2 - 4 * t * s * a 1
      * a 2 * b 0 * b 3 + 4 * t * s * a 1 * a 3 * b 0 * b 2 * b 3 + 4 * t * s * a 2 * a 3 * b 0 * b 1 * b 3 + 2 * t
      * s * a 2 * a 3 * b 1 * b 3 - 4 * t * s * a 2 * b 0 * b 1 * b 3 ^ 2 - 4 * t * s * a 2 * b 0 * b 1 * b 3 + 2 *
      t * s * a 2 * b 1 * b 3 ^ 2 + 2 * t * s * a 2 * b 1 * b 3 - 4 * t * s * a 3 ^ 2 * b 0 * b 1 * b 2 - 2 * t * s
      * a 3 ^ 2 * b 1 * b 2 + 4 * t * s * a 3 * b 0 * b 1 * b 2 * b 3 - 4 * t * s * a 3 * b 0 * b 1 * b 2 - 2 * t *
      s * a 3 * b 1 * b 2 * b 3 - 2 * t * s * a 3 * b 1 * b 2 + 6 * t * a 1 * a 2 * b 0 ^ 2 * b 3 ^ 2 + 6 * t * a 1
      * a 2 * b 0 ^ 2 * b 3 + 6 * t * a 1 * a 2 * b 0 * b 3 ^ 2 + 6 * t * a 1 * a 2 * b 0 * b 3 - 6 * t * a 1 * a 3
      * b 0 ^ 2 * b 2 * b 3 - 6 * t * a 1 * a 3 * b 0 * b 2 * b 3 + 8 * t * a 2 * b 0 * b 1 * b 3 ^ 2 + 8 * t * a 2
      * b 0 * b 1 * b 3 - 8 * t * a 3 * b 0 * b 1 * b 2 * b 3 - 2 * s ^ 3 * a 2 * a 3 * b 1 * b 3 + 2 * s ^ 3 * a 3
      ^ 2 * b 1 * b 2 + 2 * s ^ 3 * a 3 * b 1 * b 2 + 2 * s ^ 2 * a 1 * a 2 * a 3 * b 0 * b 3 - 2 * s ^ 2 * a 1 * a
      2 * b 0 * b 3 ^ 2 - 2 * s ^ 2 * a 1 * a 2 * b 0 * b 3 - 2 * s ^ 2 * a 1 * a 3 ^ 2 * b 0 * b 2 + 2 * s ^ 2 * a
      1 * a 3 * b 0 * b 2 * b 3 - 2 * s ^ 2 * a 1 * a 3 * b 0 * b 2 + 2 * s ^ 2 * a 2 * a 3 * b 0 * b 1 * b 3 + 2 *
      s ^ 2 * a 2 * a 3 * b 1 * b 3 + 2 * s ^ 2 * a 2 * b 1 * b 3 ^ 2 + 2 * s ^ 2 * a 2 * b 1 * b 3 - 2 * s ^ 2 * a
      3 ^ 2 * b 0 * b 1 * b 2 - 2 * s ^ 2 * a 3 ^ 2 * b 1 * b 2 - 2 * s ^ 2 * a 3 * b 0 * b 1 * b 2 - 2 * s ^ 2 * a
      3 * b 1 * b 2 * b 3 - 2 * s ^ 2 * a 3 * b 1 * b 2 - 2 * s * a 1 * a 2 * a 3 * b 0 ^ 2 * b 3 - 4 * s * a 1 * a
      2 * a 3 * b 0 * b 3 + 2 * s * a 1 * a 2 * b 0 ^ 2 * b 3 ^ 2 + 2 * s * a 1 * a 2 * b 0 ^ 2 * b 3 + 4 * s * a 1
      * a 2 * b 0 * b 3 ^ 2 + 4 * s * a 1 * a 2 * b 0 * b 3 + 2 * s * a 1 * a 3 ^ 2 * b 0 ^ 2 * b 2 + 4 * s * a 1 *
      a 3 ^ 2 * b 0 * b 2 - 2 * s * a 1 * a 3 * b 0 ^ 2 * b 2 * b 3 + 2 * s * a 1 * a 3 * b 0 ^ 2 * b 2 - 4 * s * a
      1 * a 3 * b 0 * b 2 * b 3 + 4 * s * a 1 * a 3 * b 0 * b 2 - 2 * s * a 2 * a 3 * b 0 * b 1 * b 3 + 2 * s * a 2
      * b 0 * b 1 * b 3 ^ 2 + 2 * s * a 2 * b 0 * b 1 * b 3 - 2 * s * a 2 * b 1 * b 3 ^ 2 - 2 * s * a 2 * b 1 * b 3
      + 2 * s * a 3 ^ 2 * b 0 * b 1 * b 2 - 2 * s * a 3 * b 0 * b 1 * b 2 * b 3 + 2 * s * a 3 * b 0 * b 1 * b 2 + 2
      * s * a 3 * b 1 * b 2 * b 3 - 4 * a 1 * a 2 * b 0 ^ 2 * b 3 ^ 2 - 4 * a 1 * a 2 * b 0 ^ 2 * b 3 - 4 * a 1 * a
      2 * b 0 * b 3 ^ 2 - 4 * a 1 * a 2 * b 0 * b 3 + 4 * a 1 * a 3 * b 0 ^ 2 * b 2 * b 3 + 4 * a 1 * a 3 * b 0 * b
      2 * b 3 - 2 * a 2 * b 0 * b 1 * b 3 ^ 2 - 2 * a 2 * b 0 * b 1 * b 3 + 2 * a 3 * b 0 * b 1 * b 2 * b 3

theorem h23_L2 (a b : Fin 4 → ℝ) : h23_ca_0_0 a b * h23_cx_0_2 a b + h23_ca_0_1 a b * h23_cx_0_1 a b + h23_ca_0_2 a
      b * h23_cx_0_0 a b + h23_cd_0_0 a b * h23_cy_0_2 a b + h23_cd_0_1 a b * h23_cy_0_1 a b + h23_cd_0_2 a b *
      h23_cy_0_0 a b + h23_cf_0_0 a b * h23_cg_0_2 a b + h23_cf_0_1 a b * h23_cg_0_1 a b + h23_cf_0_2 a b *
      h23_cg_0_0 a b + h23_cp_0_0 a b * h23_cq_0_2 a b + h23_cp_0_1 a b * h23_cq_0_1 a b + h23_cp_0_2 a b *
      h23_cq_0_0 a b - h23_ce_0_0 a b * h23_ch_0_2 a b - h23_ce_0_1 a b * h23_ch_0_1 a b - h23_ce_0_2 a b *
      h23_ch_0_0 a b - h23_cn_0_0 a b * h23_cu_0_2 a b - h23_cn_0_1 a b * h23_cu_0_1 a b - h23_cn_0_2 a b *
      h23_cu_0_0 a b = h23_R2 (1 + a 1 + a 2 + a 3) (1 + tot b) a b := by
  simp only [h23_R2, tot, h23_ca_0_0, h23_ca_0_1, h23_ca_0_2, h23_cd_0_0, h23_cd_0_1, h23_cd_0_2, h23_ce_0_0,
      h23_ce_0_1, h23_ce_0_2, h23_cf_0_0, h23_cf_0_1, h23_cf_0_2, h23_cg_0_0, h23_cg_0_1, h23_cg_0_2, h23_ch_0_0,
      h23_ch_0_1, h23_ch_0_2, h23_cn_0_0, h23_cn_0_1, h23_cn_0_2, h23_cp_0_0, h23_cp_0_1, h23_cp_0_2, h23_cq_0_0,
      h23_cq_0_1, h23_cq_0_2, h23_cu_0_0, h23_cu_0_1, h23_cu_0_2, h23_cx_0_0, h23_cx_0_1, h23_cx_0_2, h23_cy_0_0,
      h23_cy_0_1, h23_cy_0_2]
  ring

def h23_R3 (t s : ℝ) (a b : Fin 4 → ℝ) : ℝ := 4 * t * s * a 2 * b 1 * b 3 ^ 2 + 4 * t * s * a 2 * b 1 * b 3 - 4 * t
      * s * a 3 * b 1 * b 2 * b 3 - 6 * t * a 2 * b 0 * b 1 * b 3 ^ 2 - 6 * t * a 2 * b 0 * b 1 * b 3 + 6 * t * a 3
      * b 0 * b 1 * b 2 * b 3 - 2 * s ^ 2 * a 2 * a 3 * b 1 * b 3 + 2 * s ^ 2 * a 2 * b 1 * b 3 ^ 2 + 2 * s ^ 2 * a
      2 * b 1 * b 3 + 2 * s ^ 2 * a 3 ^ 2 * b 1 * b 2 - 2 * s ^ 2 * a 3 * b 1 * b 2 * b 3 + 2 * s ^ 2 * a 3 * b 1 *
      b 2 - 2 * s * a 1 * a 2 * b 0 * b 3 ^ 2 - 2 * s * a 1 * a 2 * b 0 * b 3 + 2 * s * a 1 * a 3 * b 0 * b 2 * b 3
      + 2 * s * a 2 * a 3 * b 0 * b 1 * b 3 + 2 * s * a 2 * a 3 * b 1 * b 3 - 2 * s * a 2 * b 0 * b 1 * b 3 ^ 2 - 2
      * s * a 2 * b 0 * b 1 * b 3 - 2 * s * a 3 ^ 2 * b 0 * b 1 * b 2 - 2 * s * a 3 ^ 2 * b 1 * b 2 + 2 * s * a 3 *
      b 0 * b 1 * b 2 * b 3 - 2 * s * a 3 * b 0 * b 1 * b 2 - 2 * s * a 3 * b 1 * b 2 + 2 * a 1 * a 2 * b 0 ^ 2 * b
      3 ^ 2 + 2 * a 1 * a 2 * b 0 ^ 2 * b 3 + 2 * a 1 * a 2 * b 0 * b 3 ^ 2 + 2 * a 1 * a 2 * b 0 * b 3 - 2 * a 1 *
      a 3 * b 0 ^ 2 * b 2 * b 3 - 2 * a 1 * a 3 * b 0 * b 2 * b 3 + 4 * a 2 * b 0 * b 1 * b 3 ^ 2 + 4 * a 2 * b 0 *
      b 1 * b 3 - 4 * a 3 * b 0 * b 1 * b 2 * b 3

theorem h23_L3 (a b : Fin 4 → ℝ) : h23_ca_0_1 a b * h23_cx_0_2 a b + h23_ca_0_2 a b * h23_cx_0_1 a b + h23_cd_0_1 a
      b * h23_cy_0_2 a b + h23_cd_0_2 a b * h23_cy_0_1 a b + h23_cf_0_1 a b * h23_cg_0_2 a b + h23_cf_0_2 a b *
      h23_cg_0_1 a b + h23_cp_0_1 a b * h23_cq_0_2 a b + h23_cp_0_2 a b * h23_cq_0_1 a b - h23_ce_0_1 a b *
      h23_ch_0_2 a b - h23_ce_0_2 a b * h23_ch_0_1 a b - h23_cn_0_1 a b * h23_cu_0_2 a b - h23_cn_0_2 a b *
      h23_cu_0_1 a b = h23_R3 (1 + a 1 + a 2 + a 3) (1 + tot b) a b := by
  simp only [h23_R3, tot, h23_ca_0_1, h23_ca_0_2, h23_cd_0_1, h23_cd_0_2, h23_ce_0_1, h23_ce_0_2, h23_cf_0_1,
      h23_cf_0_2, h23_cg_0_1, h23_cg_0_2, h23_ch_0_1, h23_ch_0_2, h23_cn_0_1, h23_cn_0_2, h23_cp_0_1, h23_cp_0_2,
      h23_cq_0_1, h23_cq_0_2, h23_cu_0_1, h23_cu_0_2, h23_cx_0_1, h23_cx_0_2, h23_cy_0_1, h23_cy_0_2]
  ring

def h23_R4 (t s : ℝ) (a b : Fin 4 → ℝ) : ℝ := 2 * s * a 2 * b 1 * b 3 ^ 2 + 2 * s * a 2 * b 1 * b 3 - 2 * s * a 3 *
      b 1 * b 2 * b 3 - 2 * a 2 * b 0 * b 1 * b 3 ^ 2 - 2 * a 2 * b 0 * b 1 * b 3 + 2 * a 3 * b 0 * b 1 * b 2 * b 3

theorem h23_L4 (a b : Fin 4 → ℝ) : h23_ca_0_2 a b * h23_cx_0_2 a b + h23_cd_0_2 a b * h23_cy_0_2 a b + h23_cf_0_2 a
      b * h23_cg_0_2 a b + h23_cp_0_2 a b * h23_cq_0_2 a b - h23_ce_0_2 a b * h23_ch_0_2 a b - h23_cn_0_2 a b *
      h23_cu_0_2 a b = h23_R4 (1 + a 1 + a 2 + a 3) (1 + tot b) a b := by
  simp only [h23_R4, tot, h23_ca_0_2, h23_cd_0_2, h23_ce_0_2, h23_cf_0_2, h23_cg_0_2, h23_ch_0_2, h23_cn_0_2,
      h23_cp_0_2, h23_cq_0_2, h23_cu_0_2, h23_cx_0_2, h23_cy_0_2]
  ring

theorem h23_R (t s : ℝ) (a b : Fin 4 → ℝ) (ht : 1 + tot a = a 0 + t) (hs : 1 + tot b = s) : coeffRight_23 a b =
    a 0 ^ 0 * h23_R0 t s a b + a 0 ^ 1 * h23_R1 t s a b + a 0 ^ 2 * h23_R2 t s a b + a 0 ^ 3 * h23_R3 t s a b + a 0
      ^ 4 * h23_R4 t s a b := by
  simp only [coeffRight_23, ht, hs, twoLeavesMonos_19, h23_R0, h23_R1, h23_R2, h23_R3, h23_R4, mv, mo]
  ring

theorem twoLeaves_coeff_23 (a b : Fin 4 → ℝ) : coeffLeft_23 a b = coeffRight_23 a b := by
  rw [h23_R (1 + a 1 + a 2 + a 3) (1 + tot b) a b (by simp only [tot]; ring) rfl]
  simp only [coeffLeft_23, h23_ca_0, h23_cd_0, h23_ce_0, h23_cf_0, h23_cg_0, h23_ch_0, h23_cn_0, h23_cp_0, h23_cq_0,
      h23_cu_0, h23_cx_0, h23_cy_0, ← h23_L0, ← h23_L1, ← h23_L2, ← h23_L3, ← h23_L4]
  ring

end Stars
