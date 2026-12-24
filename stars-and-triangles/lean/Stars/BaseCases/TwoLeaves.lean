import Stars.BaseCases.TwoLeavesPointwise
import Stars.BaseCases.TwoLeavesPart01
import Stars.BaseCases.TwoLeavesPart02
import Stars.BaseCases.TwoLeavesPart03
import Stars.BaseCases.TwoLeavesPart04
import Stars.BaseCases.TwoLeavesPart05
import Stars.BaseCases.TwoLeavesPart06
import Stars.BaseCases.TwoLeavesPart07
import Stars.BaseCases.TwoLeavesPart08
import Stars.BaseCases.TwoLeavesPart09
import Stars.BaseCases.TwoLeavesPart10
import Stars.BaseCases.TwoLeavesPart11
import Stars.BaseCases.TwoLeavesPart12
import Stars.BaseCases.TwoLeavesPart13

/-!
# The base identity with two leaves
-/

open KGW
namespace Stars

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem twoLeaves_coeff {q : Fin 4 → ℝ} (hq : ∀ i, 0 ≤ q i) (E a b : Fin 4 → ℝ) : QE E (Z2 a b q) =
    mean q fun k => mvv (twoLeavesRight E k (1 + tot q - (1 + tot a) - (1 + tot b)) (1 + tot a) (1 + tot b)) a b := by
  rw [twoLeaves_left, twoLeaves_hub hq E a b _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
  simp only [twoLeaves_coeff_0, twoLeaves_coeff_1, twoLeaves_coeff_2, twoLeaves_coeff_3, twoLeaves_coeff_4, twoLeaves_coeff_5, twoLeaves_coeff_6, twoLeaves_coeff_7, twoLeaves_coeff_8, twoLeaves_coeff_9, twoLeaves_coeff_10, twoLeaves_coeff_11,
      twoLeaves_coeff_12, twoLeaves_coeff_13, twoLeaves_coeff_14, twoLeaves_coeff_15, twoLeaves_coeff_16, twoLeaves_coeff_17, twoLeaves_coeff_18, twoLeaves_coeff_19, twoLeaves_coeff_20, twoLeaves_coeff_21, twoLeaves_coeff_22, twoLeaves_coeff_23,
      twoLeaves_coeff_24, twoLeaves_coeff_25, twoLeaves_coeff_26, twoLeaves_coeff_27, twoLeaves_coeff_28, twoLeaves_coeff_29, twoLeaves_coeff_30, twoLeaves_coeff_31, twoLeaves_coeff_32, twoLeaves_coeff_33, twoLeaves_coeff_34, twoLeaves_coeff_35,
      twoLeaves_coeff_36, twoLeaves_coeff_37, twoLeaves_coeff_38, twoLeaves_coeff_39, twoLeaves_coeff_40, twoLeaves_coeff_41, twoLeaves_coeff_42, twoLeaves_coeff_43, twoLeaves_coeff_44, coeffRight_0, coeffRight_1, coeffRight_2, coeffRight_3,
      coeffRight_4, coeffRight_5, coeffRight_6, coeffRight_7, coeffRight_8, coeffRight_9, coeffRight_10, coeffRight_11, coeffRight_12, coeffRight_13, coeffRight_14, coeffRight_15, coeffRight_16, coeffRight_17, coeffRight_18, coeffRight_19,
      coeffRight_20, coeffRight_21, coeffRight_22, coeffRight_23, coeffRight_24, coeffRight_25, coeffRight_26, coeffRight_27, coeffRight_28, coeffRight_29, coeffRight_30, coeffRight_31, coeffRight_32, coeffRight_33, coeffRight_34,
      coeffRight_35, coeffRight_36, coeffRight_37, coeffRight_38, coeffRight_39, coeffRight_40, coeffRight_41, coeffRight_42, coeffRight_43, coeffRight_44]
  generalize mv (twoLeavesMonos_0 (1 + tot a) (1 + tot b)) a b = g0
  generalize mv (twoLeavesMonos_1 (1 + tot a) (1 + tot b)) a b = g1
  generalize mv (twoLeavesMonos_2 (1 + tot a) (1 + tot b)) a b = g2
  generalize mv (twoLeavesMonos_3 (1 + tot a) (1 + tot b)) a b = g3
  generalize mv (twoLeavesMonos_4 (1 + tot a) (1 + tot b)) a b = g4
  generalize mv (twoLeavesMonos_5 (1 + tot a) (1 + tot b)) a b = g5
  generalize mv (twoLeavesMonos_6 (1 + tot a) (1 + tot b)) a b = g6
  generalize mv (twoLeavesMonos_7 (1 + tot a) (1 + tot b)) a b = g7
  generalize mv (twoLeavesMonos_8 (1 + tot a) (1 + tot b)) a b = g8
  generalize mv (twoLeavesMonos_9 (1 + tot a) (1 + tot b)) a b = g9
  generalize mv (twoLeavesMonos_10 (1 + tot a) (1 + tot b)) a b = g10
  generalize mv (twoLeavesMonos_11 (1 + tot a) (1 + tot b)) a b = g11
  generalize mv (twoLeavesMonos_12 (1 + tot a) (1 + tot b)) a b = g12
  generalize mv (twoLeavesMonos_13 (1 + tot a) (1 + tot b)) a b = g13
  generalize mv (twoLeavesMonos_14 (1 + tot a) (1 + tot b)) a b = g14
  generalize mv (twoLeavesMonos_15 (1 + tot a) (1 + tot b)) a b = g15
  generalize mv (twoLeavesMonos_16 (1 + tot a) (1 + tot b)) a b = g16
  generalize mv (twoLeavesMonos_17 (1 + tot a) (1 + tot b)) a b = g17
  generalize mv (twoLeavesMonos_18 (1 + tot a) (1 + tot b)) a b = g18
  generalize mv (twoLeavesMonos_19 (1 + tot a) (1 + tot b)) a b = g19
  generalize mv (twoLeavesMonos_20 (1 + tot a) (1 + tot b)) a b = g20
  generalize mv (twoLeavesMonos_21 (1 + tot a) (1 + tot b)) a b = g21
  generalize mv (twoLeavesMonos_22 (1 + tot a) (1 + tot b)) a b = g22
  generalize mv (twoLeavesMonos_23 (1 + tot a) (1 + tot b)) a b = g23
  generalize mv (twoLeavesMonos_24 (1 + tot a) (1 + tot b)) a b = g24
  generalize mv (twoLeavesMonos_25 (1 + tot a) (1 + tot b)) a b = g25
  generalize mv (twoLeavesMonos_26 (1 + tot a) (1 + tot b)) a b = g26
  generalize mv (twoLeavesMonos_27 (1 + tot a) (1 + tot b)) a b = g27
  generalize mv (twoLeavesMonos_28 (1 + tot a) (1 + tot b)) a b = g28
  generalize mv (twoLeavesMonos_29 (1 + tot a) (1 + tot b)) a b = g29
  generalize mv (twoLeavesMonos_30 (1 + tot a) (1 + tot b)) a b = g30
  generalize mv (twoLeavesMonos_31 (1 + tot a) (1 + tot b)) a b = g31
  generalize mv (twoLeavesMonos_32 (1 + tot a) (1 + tot b)) a b = g32
  generalize mv (twoLeavesMonos_33 (1 + tot a) (1 + tot b)) a b = g33
  generalize mv (twoLeavesMonos_34 (1 + tot a) (1 + tot b)) a b = g34
  generalize mv (twoLeavesMonos_35 (1 + tot a) (1 + tot b)) a b = g35
  generalize mv (twoLeavesMonos_36 (1 + tot a) (1 + tot b)) a b = g36
  generalize mv (twoLeavesMonos_37 (1 + tot a) (1 + tot b)) a b = g37
  generalize mv (twoLeavesMonos_38 (1 + tot a) (1 + tot b)) a b = g38
  generalize mv (twoLeavesMonos_39 (1 + tot a) (1 + tot b)) a b = g39
  generalize mv (twoLeavesMonos_40 (1 + tot a) (1 + tot b)) a b = g40
  generalize mv (twoLeavesMonos_41 (1 + tot a) (1 + tot b)) a b = g41
  generalize mv (twoLeavesMonos_42 (1 + tot a) (1 + tot b)) a b = g42
  generalize mv (twoLeavesMonos_43 (1 + tot a) (1 + tot b)) a b = g43
  generalize mv (twoLeavesMonos_44 (1 + tot a) (1 + tot b)) a b = g44
  generalize 1 + tot a = r
  generalize 1 + tot b = s
  simp only [tot]
  ring

theorem base2_pf : base2_st := by
  intro a b pa pb E q hq
  have ha := one_tot_ne pa
  have hb := one_tot_ne pb
  have h : ∀ k, valOp ([a, b].map Op.top) Psi (hub E q k) = mean a fun n => mean b fun m =>
      evv (twoLeavesRight E k (1 + tot q - (1 + tot a) - (1 + tot b)) (1 + tot a) (1 + tot b)) n m / ((1 + tot a) * (1 + tot
      b)) ^ 2 := by
    intro k
    simp only [List.map_cons, List.map_nil, valOp, poly_mean_sd]
    refine congrArg _ (funext fun n => congrArg _ (funext fun m => ?_))
    rw [← twoLeavesRight_eq]
    exact top2 E q k n m ha hb (G := fun u v => Psi (((hub E q k).shift a u n).shift b v m)) fun _ _ => rfl
  simp only [rhs, h, mean_div, mean_evv pa pb]
  rw [List.map_cons, List.map_cons, List.map_nil, tabOp2 ha hb, poly_QE_smul, twoLeaves_coeff hq]
  field_simp

end Stars
