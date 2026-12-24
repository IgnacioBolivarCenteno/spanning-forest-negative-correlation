import Stars.BaseCases.TwoLeavesLists

/-!
# Two leaves: coefficients of some of the 45 monomials in the bundles and the hub spokes
-/

open KGW
namespace Stars

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem twoLeaves_coeff_2 (a b : Fin 4 → ℝ) : coeffLeft_2 a b = coeffRight_2 a b := by
  simp only [coeffLeft_2, coeffRight_2, ca_0_eq, cp_0_eq, twoLeavesMonos_2, mv, mo, tot]
  ring

theorem twoLeaves_coeff_6 (a b : Fin 4 → ℝ) : coeffLeft_6 a b = coeffRight_6 a b := by
  simp only [coeffLeft_6, coeffRight_6, ca_0_eq, cc_0_eq, cn_0_eq, cs_3_eq, cx_3_eq, cy_3_eq, twoLeavesMonos_4, twoLeavesMonos_7, mv, mo, tot]
  ring

theorem twoLeaves_coeff_13 (a b : Fin 4 → ℝ) : coeffLeft_13 a b = coeffRight_13 a b := by
  simp only [coeffLeft_13, coeffRight_13, cb_0_eq, cc_0_eq, cn_0_eq, ct_2_eq, cx_2_eq, cy_2_eq, twoLeavesMonos_12, twoLeavesMonos_14, mv, mo, tot]
  ring

theorem twoLeaves_coeff_33 (a b : Fin 4 → ℝ) : coeffLeft_33 a b = coeffRight_33 a b := by
  simp only [coeffLeft_33, coeffRight_33, cn_0_eq, cr_7_eq, cw_1_eq, cw_4_eq, cz_1_eq, cz_4_eq, twoLeavesMonos_30, twoLeavesMonos_31, twoLeavesMonos_34, twoLeavesMonos_38, mv,
      mo, tot]
  ring

theorem twoLeaves_coeff_35 (a b : Fin 4 → ℝ) : coeffLeft_35 a b = coeffRight_35 a b := by
  simp only [coeffLeft_35, coeffRight_35, cw_2_eq, cz_2_eq, twoLeavesMonos_30, twoLeavesMonos_32, twoLeavesMonos_39, mv, mo, tot]
  ring

theorem twoLeaves_coeff_43 (a b : Fin 4 → ℝ) : coeffLeft_43 a b = coeffRight_43 a b := by
  simp only [coeffLeft_43, coeffRight_43, cn_0_eq, cr_4_eq, cw_0_eq, cw_4_eq, cz_0_eq, cz_4_eq, twoLeavesMonos_30, twoLeavesMonos_34, twoLeavesMonos_44, mv, mo, tot]
  ring

end Stars
