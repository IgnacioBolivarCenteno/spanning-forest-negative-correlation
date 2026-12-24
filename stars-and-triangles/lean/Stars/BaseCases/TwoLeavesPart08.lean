import Stars.BaseCases.TwoLeavesLists

/-!
# Two leaves: coefficients of some of the 45 monomials in the bundles and the hub spokes
-/

open KGW
namespace Stars

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem twoLeaves_coeff_0 (a b : Fin 4 → ℝ) : coeffLeft_0 a b = coeffRight_0 a b := by
  simp only [coeffLeft_0, coeffRight_0, ca_0_eq, cc_0_eq, twoLeavesMonos_0, mv, mo, tot]
  ring

theorem twoLeaves_coeff_5 (a b : Fin 4 → ℝ) : coeffLeft_5 a b = coeffRight_5 a b := by
  simp only [coeffLeft_5, coeffRight_5, ca_0_eq, cc_0_eq, cn_0_eq, cs_2_eq, cx_2_eq, cy_2_eq, twoLeavesMonos_4, twoLeavesMonos_6, mv, mo, tot]
  ring

theorem twoLeaves_coeff_9 (a b : Fin 4 → ℝ) : coeffLeft_9 a b = coeffRight_9 a b := by
  simp only [coeffLeft_9, coeffRight_9, cb_0_eq, cc_0_eq, twoLeavesMonos_9, mv, mo, tot]
  ring

theorem twoLeaves_coeff_27 (a b : Fin 4 → ℝ) : coeffLeft_27 a b = coeffRight_27 a b := by
  simp only [coeffLeft_27, coeffRight_27, cb_0_eq, cd_0_eq, cn_0_eq, cv_3_eq, cx_3_eq, cy_3_eq, twoLeavesMonos_25, twoLeavesMonos_28, mv, mo, tot]
  ring

theorem twoLeaves_coeff_28 (a b : Fin 4 → ℝ) : coeffLeft_28 a b = coeffRight_28 a b := by
  simp only [coeffLeft_28, coeffRight_28, cb_0_eq, cd_0_eq, cn_0_eq, cv_4_eq, cx_4_eq, cy_4_eq, twoLeavesMonos_25, twoLeavesMonos_29, mv, mo, tot]
  ring

end Stars
