import ThreeVertices.Hubs.QuinticOnSquare
import ThreeVertices.SmallPieces

/-! # Two hubs, strict and in general (step 13 of `README.md`) -/

open KGW KGW.PS Finset

namespace Three.HubAux

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

/-! ## General facts -/

theorem aff_step {a b t : ℝ} {f : ℝ → ℝ} (hf : ∀ t, f t = a + t * b) (h : ∀ t, 0 ≤ t → 0 ≤ f t) (ht : 0 ≤ t) : a ≤ f t := by
  have := (aff_nonneg (a := a) (b := b) fun s hs => by rw [← hf]; exact h s hs).2
  rw [hf]; nlinarith

theorem good_ph_mono {T : Tab} (h : Good T) {v : Fin 6 → ℝ} (hv : ∀ i, 0 ≤ v i) : Ph T ≤ Ph (ad v T) := by
  obtain ⟨m0, m1, m2, m3, m4, m5⟩ := MA_Fw T
  have hN : NN (Fw T) := h.2
  have z : Ph T = Fw T 0 0 0 0 0 0 := by unfold Fw; rw [edAll_zero]
  have s0 : Fw T 0 0 0 0 0 0 ≤ Fw T (v 0) 0 0 0 0 0 :=
    aff_step (f := fun t => Fw T t 0 0 0 0 0) (fun t => m0 t _ _ _ _ _) (fun t ht => hN _ _ _ _ _ _ ht le_rfl le_rfl le_rfl le_rfl le_rfl) (hv 0)
  have s1 : Fw T (v 0) 0 0 0 0 0 ≤ Fw T (v 0) (v 1) 0 0 0 0 :=
    aff_step (f := fun t => Fw T (v 0) t 0 0 0 0) (fun t => m1 _ t _ _ _ _) (fun t ht => hN _ _ _ _ _ _ (hv 0) ht le_rfl le_rfl le_rfl le_rfl) (hv 1)
  have s2 : Fw T (v 0) (v 1) 0 0 0 0 ≤ Fw T (v 0) (v 1) (v 2) 0 0 0 :=
    aff_step (f := fun t => Fw T (v 0) (v 1) t 0 0 0) (fun t => m2 _ _ t _ _ _) (fun t ht => hN _ _ _ _ _ _ (hv 0) (hv 1) ht le_rfl le_rfl le_rfl) (hv 2)
  have s3 : Fw T (v 0) (v 1) (v 2) 0 0 0 ≤ Fw T (v 0) (v 1) (v 2) (v 3) 0 0 :=
    aff_step (f := fun t => Fw T (v 0) (v 1) (v 2) t 0 0) (fun t => m3 _ _ _ t _ _) (fun t ht => hN _ _ _ _ _ _ (hv 0) (hv 1) (hv 2) ht le_rfl le_rfl) (hv 3)
  have s4 : Fw T (v 0) (v 1) (v 2) (v 3) 0 0 ≤ Fw T (v 0) (v 1) (v 2) (v 3) (v 4) 0 :=
    aff_step (f := fun t => Fw T (v 0) (v 1) (v 2) (v 3) t 0) (fun t => m4 _ _ _ _ t _) (fun t ht => hN _ _ _ _ _ _ (hv 0) (hv 1) (hv 2) (hv 3) ht le_rfl) (hv 4)
  have s5 : Fw T (v 0) (v 1) (v 2) (v 3) (v 4) 0 ≤ Fw T (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) :=
    aff_step (f := fun t => Fw T (v 0) (v 1) (v 2) (v 3) (v 4) t) (fun t => m5 _ _ _ _ _ t) (fun t ht => hN _ _ _ _ _ _ (hv 0) (hv 1) (hv 2) (hv 3) (hv 4) ht) (hv 5)
  rw [z]
  exact ((((s0.trans s1).trans s2).trans s3).trans s4).trans s5

theorem strict_add {T : Tab} (h : Strict T) {v : Fin 6 → ℝ} (hv : ∀ i, 0 ≤ v i) : Strict (ad v T) :=
  ⟨h.1.add_edges hv, h.2.trans_le (good_ph_mono h.1 hv)⟩

theorem adm_iff (T : Tab) : Admissible T ↔ Nn T ∧ Pos T :=
  ⟨fun h => ⟨h.nn, h.pos⟩, fun h => ⟨h.1.1, h.1.2, h.2.2⟩⟩

theorem adm_add {T : Tab} (h : Admissible T) {v : Fin 6 → ℝ} (hv : ∀ i, 0 ≤ v i) : Admissible (ad v T) := by
  obtain ⟨h1, h2⟩ := Nn_edAll h.nn (hv 0) (hv 1) (hv 2) (hv 3) (hv 4) (hv 5)
  exact (adm_iff _).2 ⟨h1, Pos_mono h2 h.pos⟩

theorem adm_of_pos {T : Tab} (h : Nn T) {v : Fin 6 → ℝ} (hv : ∀ i, 0 < v i) : Admissible (ad v T) := by
  have h1 := Nn_ad h fun i => (hv i).le
  have hn := h.1
  have h14 := h.2
  have e : ad v T 4 = T 4 + v 0 * T 14 ∧ ad v T 7 = T 7 + v 1 * T 14 ∧ ad v T 11 = T 11 + v 2 * T 14 ∧
      ad v T 10 = T 10 + v 3 * T 14 ∧ ad v T 12 = T 12 + v 4 * T 14 ∧ ad v T 13 = T 13 + v 5 * T 14 := by
    simp only [ad, edAll, ed0, ed1, ed2, ed3, ed4, ed5, Matrix.cons_val, and_self]
  obtain ⟨e4, e7, e11, e10, e12, e13⟩ := e
  have p4 : 0 < ad v T 4 := by rw [e4]; exact add_pos_of_nonneg_of_pos (hn _) (mul_pos (hv _) h14)
  have p7 : 0 < ad v T 7 := by rw [e7]; exact add_pos_of_nonneg_of_pos (hn _) (mul_pos (hv _) h14)
  have p11 : 0 < ad v T 11 := by rw [e11]; exact add_pos_of_nonneg_of_pos (hn _) (mul_pos (hv _) h14)
  have p10 : 0 < ad v T 10 := by rw [e10]; exact add_pos_of_nonneg_of_pos (hn _) (mul_pos (hv _) h14)
  have p12 : 0 < ad v T 12 := by rw [e12]; exact add_pos_of_nonneg_of_pos (hn _) (mul_pos (hv _) h14)
  have p13 : 0 < ad v T 13 := by rw [e13]; exact add_pos_of_nonneg_of_pos (hn _) (mul_pos (hv _) h14)
  have hm := h1.1
  generalize ad v T = X at *
  refine ⟨h1.1, h1.2, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [P01, P02, P03, P12, P13, P23] <;>
    linarith [hm 0, hm 1, hm 2, hm 3, hm 4, hm 5, hm 6, hm 7, hm 8, hm 9, hm 10, hm 11, hm 12, hm 13]

theorem adm_comb {S T : Tab} (hS : Admissible S) (hT : Admissible T) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Admissible (a • S + b • T) := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩ := hS
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩ := hT
  refine ⟨fun i => add_nonneg (mul_nonneg ha.le (s0 i)) (mul_nonneg hb.le (t0 i)), add_pos (mul_pos ha s1) (mul_pos hb t1), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : P01 (a • S + b • T) = a * P01 S + b * P01 T := by simp only [P01, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e]; positivity
  · have e : P02 (a • S + b • T) = a * P02 S + b * P02 T := by simp only [P02, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e]; positivity
  · have e : P03 (a • S + b • T) = a * P03 S + b * P03 T := by simp only [P03, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e]; positivity
  · have e : P12 (a • S + b • T) = a * P12 S + b * P12 T := by simp only [P12, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e]; positivity
  · have e : P13 (a • S + b • T) = a * P13 S + b * P13 T := by simp only [P13, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e]; positivity
  · have e : P23 (a • S + b • T) = a * P23 S + b * P23 T := by simp only [P23, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e]; positivity

theorem Nn_sw {T : Tab} (h : Nn T) : Nn (sw T) := by
  refine ⟨fun i => ?_, h.2⟩
  fin_cases i <;> simp only [sw, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> exact h.1 _

theorem adm_sw {T : Tab} (h : Admissible T) : Admissible (sw T) := by
  have hn := Nn_sw h.nn
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩ := h
  refine ⟨hn.1, hn.2, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [sw, P01, P02, P03, P12, P13, P23, Matrix.cons_val] at * <;> linarith

theorem strict_sw (h_perm : perm_st) {T : Tab} (h : Strict T) : Strict (sw T) := by
  have := h_perm (Equiv.swap 0 1) T
  rw [sw_eq] at this
  exact ⟨this.2.2 h.1, by rw [this.1]; exact h.2⟩

theorem adm_Sa {T : Tab} (h : Admissible T) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) : Admissible (Sa T b c) := by
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩ := h
  have u0 := t0 0; have u1 := t0 1; have u2 := t0 2; have u3 := t0 3; have u4 := t0 4
  have u5 := t0 5; have u6 := t0 6; have u7 := t0 7; have u8 := t0 8; have u9 := t0 9
  have u10 := t0 10; have u11 := t0 11; have u12 := t0 12; have u13 := t0 13
  refine ⟨fun k => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Sa_eq]
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> positivity
  · rw [Sa_eq]; simp only [Matrix.cons_val]; positivity
  · have e : P01 (Sa T b c) = T 14 * b + (T 0*(b + c) + T 1*(b + c) + T 10*(b*c + b) + T 11*(b*c + b) + T 12*(b*c + b) + T 13*(b*c + b) + T 14*b*c + T 2*(b + c) + T 3*(b + c) + T 4*(b + c) + T 5*(b*c + b) + T 6*(b*c + b) + T 7*(b*c + b) + T 8*(b*c + b) + T 9*(b*c + b)) := by
      simp only [P01, Sa_eq, Matrix.cons_val]; ring
    rw [e]; positivity
  · have e : P02 (Sa T b c) = P02 T + (T 0*(b + c) + T 1*(b + c) + T 10*b*c + T 5*(b*c + b + c) + T 6*(b*c + b + c) + T 7*(b*c + b + c) + T 8*b*c + T 9*b*c) := by
      simp only [P02, Sa_eq, Matrix.cons_val]; ring
    rw [e]; positivity
  · have e : P03 (Sa T b c) = P03 T + (T 0*(b + c) + T 11*(b*c + b + c) + T 12*b*c + T 2*(b + c) + T 5*(b*c + b + c) + T 6*b*c + T 8*(b*c + b + c) + T 9*b*c) := by
      simp only [P03, Sa_eq, Matrix.cons_val]; ring
    rw [e]; positivity
  · have e : P12 (Sa T b c) = P12 T * c + (T 0*b + T 1*b + T 10*b*c + T 5*(b*c + b) + T 6*(b*c + b) + T 7*(b*c + b) + T 8*b*c + T 9*b*c) := by
      simp only [P12, Sa_eq, Matrix.cons_val]; ring
    rw [e]; positivity
  · have e : P13 (Sa T b c) = P13 T * c + (T 0*b + T 11*(b*c + b) + T 12*b*c + T 2*b + T 5*(b*c + b) + T 6*b*c + T 8*(b*c + b) + T 9*b*c) := by
      simp only [P13, Sa_eq, Matrix.cons_val]; ring
    rw [e]; positivity
  · have e : P23 (Sa T b c) = P23 T + (T 0*(b + c) + T 13*(b*c + b + c) + T 3*(b + c) + T 5*(b*c + b + c) + T 6*b*c + T 8*b*c + T 9*(b*c + b + c)) := by
      simp only [P23, Sa_eq, Matrix.cons_val]; ring
    rw [e]; positivity

attribute [local irreducible] Ph iso0 E0 Xh ed0 TH sw Sa pp FF tt dd cc1 cc3

theorem strict_Sa (h_perm : perm_st) (h_iso : iso_scale_st) (h_pendant : pendant_st) {T : Tab} (hN : Nn T) (h : Strict T)
    {b c : ℝ} (hb : 0 ≤ b) (hc : 0 < c) : Strict (Sa T b c) := by
  have h1 := strict_sw h_perm h
  have h2 : Strict (iso0 (sw T) + c • sw T) := by
    refine ⟨h_pendant _ _ (Nn_sw hN) h1.1 hc.le, ?_⟩
    have e : iso0 (sw T) + c • sw T = (1 + c) • iso0 (sw T) + c • (sw T - iso0 (sw T)) := by
      rw [add_smul, one_smul, smul_sub]; abel
    rw [e, h_iso]
    have := h1.2
    positivity
  have h3 := strict_add (strict_sw h_perm h2) (v := ![b, 0, 0, 0, 0, 0]) (by intro i; fin_cases i <;> simp [hb])
  have e : ad ![b, 0, 0, 0, 0, 0] (sw (iso0 (sw T) + c • sw T)) = Sa T b c := by
    unfold Sa
    simp only [ad, edAll, Matrix.cons_val, ed1_zero, ed2_zero, ed3_zero, ed4_zero, ed5_zero]
  rwa [e] at h3

/-! ## Two hubs -/

/-- The table of the corner: terminal 0 in one of the two hubs. -/
theorem corner_pos (h_perm : perm_st) (h_iso : iso_scale_st) (h_pendant : pendant_st) (h_fibre : fibre2_st) {T : Tab}
    (hA : Admissible T) (hS : Strict T) {U U' a a' : ℝ} (hU : 0 < U) (hU' : 0 < U') (ha : 0 < a) (ha' : 0 < a') (h1 : a + a' = 1) :
    0 < Ph (E0 T U U' + a • (Sa T U U' - E0 T U U') + a' • (Sa (sw T) U' U - E0 T U U')) := by
  have A1 := adm_Sa hA hU hU'
  have A2 := adm_Sa (adm_sw hA) hU' hU
  have S1 := strict_Sa h_perm h_iso h_pendant hA.nn hS hU.le hU'
  have S2 := strict_Sa h_perm h_iso h_pendant (Nn_sw hA.nn) (strict_sw h_perm hS) hU'.le hU
  have e : E0 T U U' + a • (Sa T U U' - E0 T U U') + a' • (Sa (sw T) U' U - E0 T U U') = a • Sa T U U' + a' • Sa (sw T) U' U := by
    have : (a + a') • E0 T U U' = E0 T U U' := by rw [h1, one_smul]
    rw [add_smul] at this
    rw [smul_sub, smul_sub]
    nth_rewrite 1 [← this]
    abel
  have i1 := iso0_Sa T U U'
  have i2 := iso0_Sb T U U'
  have i3 : iso0 (a • Sa T U U' + a' • Sa (sw T) U' U) = E0 T U U' := by
    rw [iso0_add, iso0_smul, iso0_smul, i1, i2, ← add_smul, h1, one_smul]
  rw [e]
  refine (h_fibre 2 (a • Sa T U U' + a' • Sa (sw T) U' U) ![Sa T U U', Sa (sw T) U' U] ![a, a'] (adm_comb A1 A2 ha ha') ?_ ?_ ?_ ?_ ?_ ?_).2
  · intro i; fin_cases i
    · exact A1
    · exact A2
  · intro i; fin_cases i
    · exact S1.1
    · exact S2.1
  · intro i; rw [i3]; fin_cases i
    · exact i1
    · exact i2
  · intro i; fin_cases i
    · exact ha.le
    · exact ha'.le
  · rw [Fin.sum_univ_two, i3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [smul_sub, smul_sub]
    have : (a + a') • E0 T U U' = E0 T U U' := by rw [h1, one_smul]
    rw [add_smul] at this
    nth_rewrite 1 [← this]
    abel
  · exact ⟨0, ha, S1.2⟩

/-- Positivity from the corner condition. -/
theorem two_pos {c0 c1 c2 c3 : ℝ} (h2 : 0 ≤ c2) (h3 : 0 ≤ c3)
    (hK : ∀ e1 e2 : ℝ, 0 < e1 → 0 < e2 → 0 < c0 * e1 * e2 + (e1 + e2) * (c1 * e1 + c2 * e2))
    {d1 d2 ε : ℝ} (hd1 : 0 < d1) (hd2 : 0 < d2) (hε : 0 ≤ ε) :
    0 < c0 * (d1 + d2 + ε) * d1 * d2 + (d1 + d2 + ε) * (d1 + d2 + ε) * (c1 * d1 + c2 * d2 + c3 * ε) := by
  have hp : 0 < d1 + ε := by linarith
  have h := hK (d1 + ε) d2 hp hd2
  have ht : 0 < d1 + d2 + ε := by linarith
  have k1 : 0 < d1 * (c0 * (d1 + ε) * d2 + (d1 + ε + d2) * (c1 * (d1 + ε) + c2 * d2)) := mul_pos hd1 h
  have k2 : 0 ≤ (d1 + d2 + ε) * (c2 * d2 * ε + c3 * ε * (d1 + ε)) := by positivity
  have k3 : 0 < (d1 + ε) * (c0 * d1 * d2 + (d1 + d2 + ε) * (c1 * d1 + c2 * d2 + c3 * ε)) := by linear_combination add_pos_of_pos_of_nonneg k1 k2
  have k4 := pos_of_mul_pos_right k3 hp.le
  have k5 := mul_pos ht k4
  linear_combination k5

theorem pp_pos (h_perm : perm_st) (h_J : J_st) (h_iso : iso_scale_st) (h_o4 : order_four_st) (h_pendant : pendant_st)
    (h_fibre : fibre2_st) {T : Tab} (hA : Admissible T) (hS : Strict T) {U U' : ℝ} (hU : 0 < U) (hU' : 0 < U')
    {v w : ℝ} (hv : v ^ 2 < 1 / 4) (hw : w ^ 2 < 1 / 4) : 0 < pp T U U' v w := by
  obtain ⟨c0, h0⟩ := pp_form h_perm h_J h_iso h_o4 T hU hU'
  have hV : 0 < 1 + U := by positivity
  have hV' : 0 < 1 + U' := by positivity
  have c2 : 0 ≤ cc1 (sw T) U' U := by
    have := (strict_Sa h_perm h_iso h_pendant (Nn_sw hA.nn) (strict_sw h_perm hS) hU'.le hU).2
    unfold cc1; positivity
  have c3 : 0 ≤ cc3 T U U' := by have := hS.2; unfold cc3; positivity
  have hK1 : ∀ x y : ℝ, 0 < x → 0 < y → U * x + U' * y = 1 →
      0 < (x / (1 + U) + y / (1 + U')) * (c0 * (x / (1 + U)) * (y / (1 + U')) + (x / (1 + U) + y / (1 + U')) *
        (cc1 T U U' * (x / (1 + U)) + cc1 (sw T) U' U * (y / (1 + U')))) := by
    intro x y hx hy hxy
    have hc := corner_pos h_perm h_iso h_pendant h_fibre hA hS hU hU' (mul_pos hU hx) (mul_pos hU' hy) hxy
    have hcc := corner_cont T (U * x) (U' * y) (b := fun s => U * (1 - s * x)) (c := fun s => U' * (1 - s * y))
      (by fun_prop) (by fun_prop)
    have h := eq_at_zero hcc (g := fun s =>
      (x / (1 + U) * (1 - s * x) + y / (1 + U') * (1 - s * y) + s * (x - y) ^ 2) *
        (c0 * (x / (1 + U) * (1 - s * x)) * (y / (1 + U') * (1 - s * y)) +
          (x / (1 + U) * (1 - s * x) + y / (1 + U') * (1 - s * y) + s * (x - y) ^ 2) *
            (cc1 T U U' * (x / (1 + U) * (1 - s * x)) + cc1 (sw T) U' U * (y / (1 + U') * (1 - s * y)) + cc3 T U U' * (s * (x - y) ^ 2))))
      (by fun_prop) (fun s hs => by
        have h2 : pp T U U' (-1 / 2 + s * x) (-1 / 2 + s * y) = s ^ 3 * Ph (cE T (U * x) (U' * y) s (U * (1 - s * x)) (U' * (1 - s * y))
            + cD T (U * x) (U' * y) s (U * (1 - s * x)) (U' * (1 - s * y))) := by
          rw [← corner h_iso]; unfold pp
          rw [show U * (1 / 2 + (-1 / 2 + s * x)) = s * (U * x) by ring, show U' * (1 / 2 + (-1 / 2 + s * y)) = s * (U' * y) by ring,
            show U * (1 / 2 - (-1 / 2 + s * x)) = U * (1 - s * x) by ring, show U' * (1 / 2 - (-1 / 2 + s * y)) = U' * (1 - s * y) by ring]
        have h1 := h0 (-1 / 2 + s * x) (-1 / 2 + s * y)
        rw [h2] at h1
        apply mul_left_cancel₀ (pow_ne_zero 3 hs)
        rw [h1]
        unfold FF tt dd; ring)
    rw [corner_zero] at h
    simp only [zero_mul, sub_zero, mul_one, add_zero, mul_zero] at h
    rw [h] at hc
    exact hc
  have hK : ∀ e1 e2 : ℝ, 0 < e1 → 0 < e2 → 0 < c0 * e1 * e2 + (e1 + e2) * (cc1 T U U' * e1 + cc1 (sw T) U' U * e2) := by
    intro e1 e2 h1 h2
    have hL : 0 < U * (1 + U) * e1 + U' * (1 + U') * e2 := by positivity
    obtain ⟨l, hl⟩ : ∃ l, l = (U * (1 + U) * e1 + U' * (1 + U') * e2)⁻¹ := ⟨_, rfl⟩
    have hl0 : 0 < l := by rw [hl]; exact inv_pos.2 hL
    have h := hK1 (l * ((1 + U) * e1)) (l * ((1 + U') * e2)) (by positivity) (by positivity) (by
      have : l * (U * (1 + U) * e1 + U' * (1 + U') * e2) = 1 := by rw [hl]; exact inv_mul_cancel₀ hL.ne'
      linear_combination this)
    have q1 : l * ((1 + U) * e1) / (1 + U) = l * e1 := by field_simp
    have q2 : l * ((1 + U') * e2) / (1 + U') = l * e2 := by field_simp
    rw [q1, q2] at h
    have h' : 0 < (l ^ 3 * (e1 + e2)) * (c0 * e1 * e2 + (e1 + e2) * (cc1 T U U' * e1 + cc1 (sw T) U' U * e2)) := by
      linear_combination h
    exact pos_of_mul_pos_right h' (by positivity)
  have hd1 : 0 < dd U v := by unfold dd; exact div_pos (by linarith) hV
  have hd2 : 0 < dd U' w := by unfold dd; exact div_pos (by linarith) hV'
  have h := two_pos c2 c3 hK hd1 hd2 (sq_nonneg (v - w))
  rw [h0]
  unfold FF tt
  exact h

theorem fin2_eta (a : Fin 2 → ℝ) : a = ![a 0, a 1] := by funext i; fin_cases i <;> rfl

theorem TH_14_pos {T : Tab} (h : Nn T) {a0 a1 b0 b1 : ℝ} (h0 : 0 ≤ a0) (h1 : 0 ≤ a1) (h2 : 0 ≤ b0) (h3 : 0 ≤ b1) :
    0 < TH T ![a0, a1] ![b0, b1] 14 := by
  rw [TH_14]
  have n := h.1
  have p := h.2
  have := n 1; have := n 2; have := n 4; have := n 6; have := n 7; have := n 8; have := n 10; have := n 11; have := n 12
  positivity

theorem hubs2_end (h_perm : perm_st) (h_J : J_st) (h_iso : iso_scale_st) (h_o4 : order_four_st) (h_path : path_st)
    (h_pendant : pendant_st) (h_fibre : fibre2_st) : hubs2_st := by
  intro β a b hA hS ha hb
  rw [fin2_eta a, fin2_eta b]
  have a0 := ha 0; have a1 := ha 1; have b0 := hb 0; have b1 := hb 1
  generalize a 0 = a0' at *
  generalize a 1 = a1' at *
  generalize b 0 = b0' at *
  generalize b 1 = b1' at *
  obtain ⟨U, hU⟩ : ∃ U, U = a0' + b0' := ⟨_, rfl⟩
  obtain ⟨U', hU'⟩ : ∃ U', U' = a1' + b1' := ⟨_, rfl⟩
  have pU : 0 < U := by rw [hU]; positivity
  have pU' : 0 < U' := by rw [hU']; positivity
  have hpos : ∀ s ∈ Set.Icc (0:ℝ) 1, 0 < Ph (TH β ![a0', s * a1'] ![b0', U' - s * a1']) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h | h
    · rw [← h, zero_mul, sub_zero, Ph_side h_iso]
      have := (strict_Sa h_perm h_iso h_pendant hA.nn hS b0.le pU').2
      positivity
    · have h1 : s * a1' ≤ a1' := by nlinarith [hs.2]
      have h2 : 0 < s * a1' := mul_pos h a1
      have hx0 : 0 < a0' / U := by positivity
      have hx1 : a0' / U < 1 := by rw [div_lt_one pU]; linarith
      have hy0 : 0 < s * a1' / U' := by positivity
      have hy1 : s * a1' / U' < 1 := by rw [div_lt_one pU']; linarith
      have hp := pp_pos h_perm h_J h_iso h_o4 h_pendant h_fibre hA hS pU pU' (v := a0' / U - 1 / 2) (w := s * a1' / U' - 1 / 2)
        (by nlinarith) (by nlinarith)
      unfold pp at hp
      have e1 : U * (1 / 2 + (a0' / U - 1 / 2)) = a0' := by field_simp; ring
      have e2 : U' * (1 / 2 + (s * a1' / U' - 1 / 2)) = s * a1' := by field_simp; ring
      have e3 : U * (1 / 2 - (a0' / U - 1 / 2)) = b0' := by
        have : U * (1 / 2 - (a0' / U - 1 / 2)) = U - a0' := by field_simp; ring
        rw [this, hU]; ring
      have e4 : U' * (1 / 2 - (s * a1' / U' - 1 / 2)) = U' - s * a1' := by field_simp; ring
      rwa [e1, e2, e3, e4] at hp
  have hg := h_path (fun s => TH β ![a0', s * a1'] ![b0', U' - s * a1'])
    (TH_cont continuous_const (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)).continuousOn
    (fun s hs => TH_14_pos hA.nn a0.le (mul_nonneg hs.1 a1.le) b0.le (by nlinarith [hs.1, hs.2]))
    hpos (by
      show Good (TH β ![a0', 0 * a1'] ![b0', U' - 0 * a1'])
      rw [zero_mul, sub_zero, TH_side]
      exact h_pendant _ _ (adm_Sa hA b0 pU').nn (strict_Sa h_perm h_iso h_pendant hA.nn hS b0.le pU').1 a0.le)
    1 (Set.right_mem_Icc.2 zero_le_one)
  have hp1 := hpos 1 (Set.right_mem_Icc.2 zero_le_one)
  have e : U' - 1 * a1' = b1' := by rw [hU']; ring
  have hg' : Good (TH β ![a0', 1 * a1'] ![b0', U' - 1 * a1']) := hg
  rw [e, one_mul] at hg' hp1
  exact ⟨hg', hp1⟩

theorem two_hubs_end (h_hubs2 : hubs2_st) : two_hubs_st := by
  intro β a b hN hG ha hb
  rw [fin2_eta a, fin2_eta b]
  have a0 := ha 0; have a1 := ha 1; have b0 := hb 0; have b1 := hb 1
  generalize a 0 = a0' at *
  generalize a 1 = a1' at *
  generalize b 0 = b0' at *
  generalize b 1 = b1' at *
  have hc : Continuous fun ε : ℝ => TH (ad (fun _ => ε) β) ![a0' + ε, a1' + ε] ![b0' + ε, b1' + ε] :=
    TH_cont (continuous_edAll_w continuous_id continuous_id continuous_id continuous_id continuous_id continuous_id continuous_const)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have z : ad (fun _ => (0:ℝ)) β = β := ad_zero β
  have h := good_of_small hc.continuousAt (fun ε hε => by
    refine (h_hubs2 _ _ _ (adm_of_pos hN fun _ => hε) ⟨hG.add_edges fun _ => hε.le, hG.ph_ad_pos fun _ => hε⟩ ?_ ?_).1
    · intro i; fin_cases i
      · exact add_pos_of_nonneg_of_pos a0 hε
      · exact add_pos_of_nonneg_of_pos a1 hε
    · intro i; fin_cases i
      · exact add_pos_of_nonneg_of_pos b0 hε
      · exact add_pos_of_nonneg_of_pos b1 hε) (by
    rw [z]; simp only [add_zero]; exact TH_14_pos hN a0 a1 b0 b1)
  beta_reduce at h
  rw [z] at h
  simpa only [add_zero] using h

end Three.HubAux
