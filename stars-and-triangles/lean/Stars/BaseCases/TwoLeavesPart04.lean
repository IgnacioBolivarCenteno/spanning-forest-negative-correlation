import Stars.BaseCases.TwoLeavesLists

/-!
# Two leaves: coefficients of some of the 45 monomials in the bundles and the hub spokes
-/

open KGW
namespace Stars

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem twoLeaves_coeff_12 (a b : Fin 4 → ℝ) : coeffLeft_12 a b = coeffRight_12 a b := by
  simp only [coeffLeft_12, coeffRight_12, cb_0_eq, cc_0_eq, cn_0_eq, ct_1_eq, cx_1_eq, cy_1_eq, twoLeavesMonos_12, twoLeavesMonos_13, mv, mo, tot]
  ring

theorem twoLeaves_coeff_14 (a b : Fin 4 → ℝ) : coeffLeft_14 a b = coeffRight_14 a b := by
  simp only [coeffLeft_14, coeffRight_14, cb_0_eq, cc_0_eq, cn_0_eq, ct_3_eq, cx_3_eq, cy_3_eq, twoLeavesMonos_12, twoLeavesMonos_15, mv, mo, tot]
  ring

theorem twoLeaves_coeff_17 (a b : Fin 4 → ℝ) : coeffLeft_17 a b = coeffRight_17 a b := by
  simp only [coeffLeft_17, coeffRight_17, ca_0_eq, cd_0_eq, twoLeavesMonos_17, mv, mo, tot]
  ring

theorem twoLeaves_coeff_34 (a b : Fin 4 → ℝ) : coeffLeft_34 a b = coeffRight_34 a b := by
  simp only [coeffLeft_34, coeffRight_34, cn_0_eq, cr_1_eq, cw_0_eq, cw_1_eq, cz_0_eq, cz_1_eq, twoLeavesMonos_30, twoLeavesMonos_31, twoLeavesMonos_35, mv, mo, tot]
  ring

theorem twoLeaves_coeff_36 (a b : Fin 4 → ℝ) : coeffLeft_36 a b = coeffRight_36 a b := by
  simp only [coeffLeft_36, coeffRight_36, cn_0_eq, cr_8_eq, cw_2_eq, cw_3_eq, cz_2_eq, cz_3_eq, twoLeavesMonos_30, twoLeavesMonos_32, twoLeavesMonos_33, twoLeavesMonos_40, mv,
      mo, tot]
  ring

theorem twoLeaves_coeff_39 (a b : Fin 4 → ℝ) : coeffLeft_39 a b = coeffRight_39 a b := by
  simp only [coeffLeft_39, coeffRight_39, cw_3_eq, cz_3_eq, twoLeavesMonos_30, twoLeavesMonos_33, twoLeavesMonos_42, mv, mo, tot]
  ring

end Stars
