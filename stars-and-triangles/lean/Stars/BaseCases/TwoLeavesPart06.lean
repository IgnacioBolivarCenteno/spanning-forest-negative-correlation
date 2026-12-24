import Stars.BaseCases.TwoLeavesLists

/-!
# Two leaves: coefficients of some of the 45 monomials in the bundles and the hub spokes
-/

open KGW
namespace Stars

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem twoLeaves_coeff_1 (a b : Fin 4 → ℝ) : coeffLeft_1 a b = coeffRight_1 a b := by
  simp only [coeffLeft_1, coeffRight_1, cc_0_eq, cq_0_eq, twoLeavesMonos_1, mv, mo, tot]
  ring

theorem twoLeaves_coeff_4 (a b : Fin 4 → ℝ) : coeffLeft_4 a b = coeffRight_4 a b := by
  simp only [coeffLeft_4, coeffRight_4, ca_0_eq, cc_0_eq, cn_0_eq, cs_1_eq, cx_1_eq, cy_1_eq, twoLeavesMonos_4, twoLeavesMonos_5, mv, mo, tot]
  ring

theorem twoLeaves_coeff_7 (a b : Fin 4 → ℝ) : coeffLeft_7 a b = coeffRight_7 a b := by
  simp only [coeffLeft_7, coeffRight_7, ca_0_eq, cc_0_eq, cn_0_eq, cs_4_eq, cx_4_eq, cy_4_eq, twoLeavesMonos_4, twoLeavesMonos_8, mv, mo, tot]
  ring

theorem twoLeaves_coeff_30 (a b : Fin 4 → ℝ) : coeffLeft_30 a b = coeffRight_30 a b := by
  simp only [coeffLeft_30, coeffRight_30, cw_1_eq, cz_1_eq, twoLeavesMonos_30, twoLeavesMonos_31, twoLeavesMonos_35, mv, mo, tot]
  ring

theorem twoLeaves_coeff_32 (a b : Fin 4 → ℝ) : coeffLeft_32 a b = coeffRight_32 a b := by
  simp only [coeffLeft_32, coeffRight_32, cn_0_eq, cr_6_eq, cw_1_eq, cw_3_eq, cz_1_eq, cz_3_eq, twoLeavesMonos_30, twoLeavesMonos_31, twoLeavesMonos_33, twoLeavesMonos_37, mv,
      mo, tot]
  ring

theorem twoLeaves_coeff_41 (a b : Fin 4 → ℝ) : coeffLeft_41 a b = coeffRight_41 a b := by
  simp only [coeffLeft_41, coeffRight_41, cn_0_eq, cr_3_eq, cw_0_eq, cw_3_eq, cz_0_eq, cz_3_eq, twoLeavesMonos_30, twoLeavesMonos_33, twoLeavesMonos_42, mv, mo, tot]
  ring

end Stars
