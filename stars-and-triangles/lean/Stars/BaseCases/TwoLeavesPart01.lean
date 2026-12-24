import Stars.BaseCases.TwoLeavesLists

/-!
# Two leaves: coefficients of some of the 45 monomials in the bundles and the hub spokes
-/

open KGW
namespace Stars

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem twoLeaves_coeff_26 (a b : Fin 4 → ℝ) : coeffLeft_26 a b = coeffRight_26 a b := by
  simp only [coeffLeft_26, coeffRight_26, cb_0_eq, cd_0_eq, cn_0_eq, cv_2_eq, cx_2_eq, cy_2_eq, twoLeavesMonos_25, twoLeavesMonos_27, mv, mo, tot]
  ring

end Stars
