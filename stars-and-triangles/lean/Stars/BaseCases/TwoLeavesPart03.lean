import Stars.BaseCases.TwoLeavesLists

/-!
# Two leaves: coefficients of some of the 45 monomials in the bundles and the hub spokes
-/

open KGW
namespace Stars

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem twoLeaves_coeff_10 (a b : Fin 4 → ℝ) : coeffLeft_10 a b = coeffRight_10 a b := by
  simp only [coeffLeft_10, coeffRight_10, ce_0_eq, cf_0_eq, cg_0_eq, ch_0_eq, cp_0_eq, cq_0_eq, twoLeavesMonos_10, mv, mo, tot]
  ring

theorem twoLeaves_coeff_18 (a b : Fin 4 → ℝ) : coeffLeft_18 a b = coeffRight_18 a b := by
  simp only [coeffLeft_18, coeffRight_18, cd_0_eq, cq_0_eq, twoLeavesMonos_18, mv, mo, tot]
  ring

theorem twoLeaves_coeff_21 (a b : Fin 4 → ℝ) : coeffLeft_21 a b = coeffRight_21 a b := by
  simp only [coeffLeft_21, coeffRight_21, ca_0_eq, cd_0_eq, cn_0_eq, cu_3_eq, cx_3_eq, cy_3_eq, twoLeavesMonos_19, twoLeavesMonos_22, mv, mo, tot]
  ring

theorem twoLeaves_coeff_25 (a b : Fin 4 → ℝ) : coeffLeft_25 a b = coeffRight_25 a b := by
  simp only [coeffLeft_25, coeffRight_25, cb_0_eq, cd_0_eq, cn_0_eq, cv_1_eq, cx_1_eq, cy_1_eq, twoLeavesMonos_25, twoLeavesMonos_26, mv, mo, tot]
  ring

theorem twoLeaves_coeff_40 (a b : Fin 4 → ℝ) : coeffLeft_40 a b = coeffRight_40 a b := by
  simp only [coeffLeft_40, coeffRight_40, cn_0_eq, cr_10_eq, cw_3_eq, cw_4_eq, cz_3_eq, cz_4_eq, twoLeavesMonos_30, twoLeavesMonos_33, twoLeavesMonos_34, twoLeavesMonos_43, mv,
      mo, tot]
  ring

end Stars
