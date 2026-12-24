import Stars.BaseCases.TwoLeavesLists

/-!
# Two leaves: coefficients of some of the 45 monomials in the bundles and the hub spokes
-/

open KGW
namespace Stars

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem twoLeaves_coeff_3 (a b : Fin 4 → ℝ) : coeffLeft_3 a b = coeffRight_3 a b := by
  simp only [coeffLeft_3, coeffRight_3, ce_0_eq, cf_0_eq, cg_0_eq, ch_0_eq, cp_0_eq, cq_0_eq, twoLeavesMonos_3, mv, mo, tot]
  ring

theorem twoLeaves_coeff_11 (a b : Fin 4 → ℝ) : coeffLeft_11 a b = coeffRight_11 a b := by
  simp only [coeffLeft_11, coeffRight_11, cb_0_eq, cp_0_eq, twoLeavesMonos_11, mv, mo, tot]
  ring

theorem twoLeaves_coeff_20 (a b : Fin 4 → ℝ) : coeffLeft_20 a b = coeffRight_20 a b := by
  simp only [coeffLeft_20, coeffRight_20, ca_0_eq, cd_0_eq, cn_0_eq, cu_2_eq, cx_2_eq, cy_2_eq, twoLeavesMonos_19, twoLeavesMonos_21, mv, mo, tot]
  ring

theorem twoLeaves_coeff_22 (a b : Fin 4 → ℝ) : coeffLeft_22 a b = coeffRight_22 a b := by
  simp only [coeffLeft_22, coeffRight_22, ca_0_eq, cd_0_eq, cn_0_eq, cu_4_eq, cx_4_eq, cy_4_eq, twoLeavesMonos_19, twoLeavesMonos_23, mv, mo, tot]
  ring

theorem twoLeaves_coeff_31 (a b : Fin 4 → ℝ) : coeffLeft_31 a b = coeffRight_31 a b := by
  simp only [coeffLeft_31, coeffRight_31, cn_0_eq, cr_5_eq, cw_1_eq, cw_2_eq, cz_1_eq, cz_2_eq, twoLeavesMonos_30, twoLeavesMonos_31, twoLeavesMonos_32, twoLeavesMonos_36, mv,
      mo, tot]
  ring

end Stars
