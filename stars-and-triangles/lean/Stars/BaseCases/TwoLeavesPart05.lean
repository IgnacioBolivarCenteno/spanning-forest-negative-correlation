import Stars.BaseCases.TwoLeavesLists

/-!
# Two leaves: coefficients of some of the 45 monomials in the bundles and the hub spokes
-/

open KGW
namespace Stars

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem twoLeaves_coeff_15 (a b : Fin 4 → ℝ) : coeffLeft_15 a b = coeffRight_15 a b := by
  simp only [coeffLeft_15, coeffRight_15, cb_0_eq, cc_0_eq, cn_0_eq, ct_4_eq, cx_4_eq, cy_4_eq, twoLeavesMonos_12, twoLeavesMonos_16, mv, mo, tot]
  ring

theorem twoLeaves_coeff_19 (a b : Fin 4 → ℝ) : coeffLeft_19 a b = coeffRight_19 a b := by
  simp only [coeffLeft_19, coeffRight_19, ca_0_eq, cd_0_eq, cn_0_eq, cu_1_eq, cx_1_eq, cy_1_eq, twoLeavesMonos_19, twoLeavesMonos_20, mv, mo, tot]
  ring

theorem twoLeaves_coeff_24 (a b : Fin 4 → ℝ) : coeffLeft_24 a b = coeffRight_24 a b := by
  simp only [coeffLeft_24, coeffRight_24, cb_0_eq, cd_0_eq, twoLeavesMonos_24, mv, mo, tot]
  ring

theorem twoLeaves_coeff_37 (a b : Fin 4 → ℝ) : coeffLeft_37 a b = coeffRight_37 a b := by
  simp only [coeffLeft_37, coeffRight_37, cn_0_eq, cr_9_eq, cw_2_eq, cw_4_eq, cz_2_eq, cz_4_eq, twoLeavesMonos_30, twoLeavesMonos_32, twoLeavesMonos_34, twoLeavesMonos_41, mv,
      mo, tot]
  ring

theorem twoLeaves_coeff_38 (a b : Fin 4 → ℝ) : coeffLeft_38 a b = coeffRight_38 a b := by
  simp only [coeffLeft_38, coeffRight_38, cn_0_eq, cr_2_eq, cw_0_eq, cw_2_eq, cz_0_eq, cz_2_eq, twoLeavesMonos_30, twoLeavesMonos_32, twoLeavesMonos_39, mv, mo, tot]
  ring

theorem twoLeaves_coeff_42 (a b : Fin 4 → ℝ) : coeffLeft_42 a b = coeffRight_42 a b := by
  simp only [coeffLeft_42, coeffRight_42, cw_4_eq, cz_4_eq, twoLeavesMonos_30, twoLeavesMonos_34, twoLeavesMonos_44, mv, mo, tot]
  ring

end Stars
