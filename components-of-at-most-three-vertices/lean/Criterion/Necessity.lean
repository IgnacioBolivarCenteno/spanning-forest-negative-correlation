import Criterion.NecessityTools

/-!
# The criterion in the seven numbers

For a table with nonnegative entries and positive marginals, the 64 coefficients are nonnegative iff the seven numbers lie in
the closure of the region. For the direction from the signs to the region, two paths of tables with `Phi > 0` lead from
a complete graph to the given table with small weights added.
-/

namespace KGW.PS

set_option maxRecDepth 20000
set_option linter.all false

open Filter Topology

attribute [local irreducible] ed0 ed1 ed2 ed3 ed4 ed5 edAll Ph inv7

/-- Necessity for tables with discrete weight 1. -/
theorem nec_norm (S : Table ℝ) (hN : Nn S) (h1 : S 14 = 1) (hP : Pos S) (hF : NN (Fw S)) :
    inv7 S ∈ closure Reg := by
  obtain ⟨y0, y1, y2, y3, y5, y6, y8, y9, hR⟩ := R0_eq S h1
  have hsh : ∀ t, edAll (t - S 4) (t - S 7) (t - S 11) (t - S 10) (t - S 12) (t - S 13) S = edAll t t t t t t (Ry y0 y1 y2 y3 y5 y6 y8 y9) := by
    intro t; rw [← hR, ← edAll_add]; simp only [sub_eq_add_neg]
  have cR : Continuous (fun l : ℝ => Ry (l*y0) (l*y1) (l*y2) (l*y3) (l*y5) (l*y6) (l*y8) (l*y9)) := by
    rw [continuous_pi_iff]; intro i; fin_cases i <;> simp [Ry] <;> fun_prop
  obtain ⟨C, hC⟩ := diag_pos (fun l => Fw (Ry (l*y0) (l*y1) (l*y2) (l*y3) (l*y5) (l*y6) (l*y8) (l*y9)))
    (fun l => MA_Fw _) (fun x0 x1 x2 x3 x4 x5 => continuous_Ph.comp
      ((continuous_edAll x0 x1 x2 x3 x4 x5).comp cR)) (fun l => top4 _ _ _ _ _ _ _ _)
  obtain ⟨M, hM0, hMb⟩ : ∃ M : ℝ, 0 ≤ M ∧ |y0| ≤ M ∧ |y1| ≤ M ∧ |y2| ≤ M ∧ |y3| ≤ M ∧ |y5| ≤ M ∧ |y6| ≤ M ∧ |y8| ≤ M ∧ |y9| ≤ M := by
    refine ⟨|y0| + |y1| + |y2| + |y3| + |y5| + |y6| + |y8| + |y9|, by positivity, ?_⟩
    have := abs_nonneg y0; have := abs_nonneg y1; have := abs_nonneg y2; have := abs_nonneg y3; have := abs_nonneg y5; have := abs_nonneg y6; have := abs_nonneg y8; have := abs_nonneg y9
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨b0, b1, b2, b3, b5, b6, b8, b9⟩ := hMb
  obtain ⟨hn, h14⟩ := hN
  have n4 := hn 4
  have n7 := hn 7
  have n11 := hn 11
  have n10 := hn 10
  have n12 := hn 12
  have n13 := hn 13
  obtain ⟨t, t1, tC, tM, t4, t7, t11, t10, t12, t13⟩ : ∃ t : ℝ, 1 ≤ t ∧ C ≤ t ∧ 2*M + 1 ≤ t ∧
      0 < t - S 4 ∧ 0 < t - S 7 ∧ 0 < t - S 11 ∧ 0 < t - S 10 ∧ 0 < t - S 12 ∧ 0 < t - S 13 := by
    refine ⟨|C| + 2*M + 1 + S 4 + S 7 + S 11 + S 10 + S 12 + S 13, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith [abs_nonneg C, le_abs_self C]
  have tpos : 0 < t := by linarith
  have pmap : ∀ y l : ℝ, |y| ≤ M → l ∈ Set.Icc (0:ℝ) 1 → -M ≤ l*y := by
    intro y l hy hl
    have h1 := neg_abs_le (l*y)
    rw [abs_mul, abs_of_nonneg hl.1] at h1
    have h2 := mul_le_mul hl.2 hy (abs_nonneg y) zero_le_one
    linarith
  -- first path: from the complete graph with equal weights
  have p1 : inv7 (edAll t t t t t t (Ry ((1:ℝ)*y0) ((1:ℝ)*y1) ((1:ℝ)*y2) ((1:ℝ)*y3) ((1:ℝ)*y5) ((1:ℝ)*y6) ((1:ℝ)*y8) ((1:ℝ)*y9))) ∈ Reg := by
    refine reg_path (f := fun l : ℝ => edAll t t t t t t (Ry (l*y0) (l*y1) (l*y2) (l*y3) (l*y5) (l*y6) (l*y8) (l*y9)))
      (s := Set.Icc 0 1) (a := 0) (b := 1) isPreconnected_Icc
      ((continuous_edAll t t t t t t).comp cR).continuousOn (fun l hl => ?_) (fun l hl => ?_)
      (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) ?_
    · exact large_pos M t hM0 tM _ _ _ _ _ _ _ _ (pmap _ _ b0 hl) (pmap _ _ b1 hl) (pmap _ _ b2 hl) (pmap _ _ b3 hl) (pmap _ _ b5 hl) (pmap _ _ b6 hl) (pmap _ _ b8 hl) (pmap _ _ b9 hl)
    · exact hC t t1 tC l hl
    · have h0 := hC t t1 tC 0 (Set.left_mem_Icc.2 zero_le_one)
      simp only [zero_mul] at h0 ⊢
      exact base_reg t tpos h0
  simp only [one_mul] at p1
  have F1 : 0 < Fw S (t - S 4) (t - S 7) (t - S 11) (t - S 10) (t - S 12) (t - S 13) := by
    have h0 := hC t t1 tC 1 (Set.right_mem_Icc.2 zero_le_one)
    simp only [one_mul] at h0
    unfold Fw at h0 ⊢
    rw [hsh]; exact h0
  rw [← hsh] at p1
  -- second path: down to small equal weights
  have p2 : ∀ η : ℝ, 0 < η → inv7 (edAll η η η η η η S) ∈ Reg := by
    intro η hη
    have wpos : ∀ a l : ℝ, 0 < a → l ∈ Set.Icc (0:ℝ) 1 → 0 < a + l*(η - a) := by
      intro a l ha hl
      have e : a + l*(η - a) = (1 - l)*a + l*η := by ring
      rw [e]
      rcases hl.1.lt_or_eq with h | h
      · have := mul_nonneg (sub_nonneg.2 hl.2) ha.le; have := mul_pos h hη; linarith
      · rw [← h]; linarith
    have cw : ∀ a : ℝ, Continuous (fun l : ℝ => a + l*(η - a)) := fun a => by fun_prop
    have := reg_path (f := fun l : ℝ => edAll ((t - S 4) + l*(η - (t - S 4))) ((t - S 7) + l*(η - (t - S 7))) ((t - S 11) + l*(η - (t - S 11))) ((t - S 10) + l*(η - (t - S 10))) ((t - S 12) + l*(η - (t - S 12))) ((t - S 13) + l*(η - (t - S 13))) S)
      (s := Set.Icc 0 1) (a := 0) (b := 1) isPreconnected_Icc
      (continuous_edAll_w (cw _) (cw _) (cw _) (cw _) (cw _) (cw _) continuous_const).continuousOn
      (fun l hl => Pos_edAll ⟨hn, h14⟩ hP (wpos _ l t4 hl).le (wpos _ l t7 hl).le (wpos _ l t11 hl).le (wpos _ l t10 hl).le (wpos _ l t12 hl).le (wpos _ l t13 hl).le)
      (fun l hl => MA_strict (Fw S) (MA_Fw S) hF _ _ _ _ _ _ _ _ _ _ _ _
        t4.le t7.le t11.le t10.le t12.le t13.le
        (wpos _ l t4 hl) (wpos _ l t7 hl) (wpos _ l t11 hl) (wpos _ l t10 hl) (wpos _ l t12 hl) (wpos _ l t13 hl) F1)
      (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
      (by simp only [zero_mul, add_zero]; exact p1)
    simp only [one_mul, add_sub_cancel] at this
    exact this
  have ht : Tendsto (fun η : ℝ => inv7 (edAll η η η η η η S)) (𝓝[>] 0) (𝓝 (inv7 S)) := by
    have c1 : Continuous (fun η : ℝ => edAll η η η η η η S) :=
      continuous_edAll_w continuous_id continuous_id continuous_id continuous_id continuous_id
        continuous_id continuous_const
    have c2 : ContinuousAt (fun η : ℝ => inv7 (edAll η η η η η η S)) 0 := by
      refine ContinuousAt.comp (g := inv7) ?_ c1.continuousAt
      rw [edAll_zero]; exact inv7_contAt S hP
    have c3 := c2.tendsto
    rw [edAll_zero] at c3
    exact c3.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact p2 η hη

/-- **Matrix criterion, in the seven numbers.** For a nonnegative table with positive discrete
weight and positive pair marginals, all 64 signs hold iff the seven numbers lie in the closure of
the region. -/
theorem allSigns_iff_closure (T : Table ℝ) (hN : Nn T) (hP : Pos T) :
    AllSigns T ↔ inv7 T ∈ closure Reg := by
  constructor
  · intro h
    have hF := (allSigns_iff T hN).1 h
    have hc : 0 < (T 14)⁻¹ := inv_pos.2 hN.2
    obtain ⟨hp, hi⟩ := inv7_smul T hP _ hc
    rw [← hi]
    refine nec_norm _ ⟨fun i => mul_nonneg hc.le (hN.1 i), ?_⟩ ?_ hp ?_
    · exact mul_pos hc hN.2
    · exact inv_mul_cancel₀ hN.2.ne'
    · intro x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5
      have := hF x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5
      unfold Fw at this ⊢
      rw [edAll_smul, Ph_smul]
      exact mul_nonneg (by positivity) this
  · intro h
    rw [allSigns_iff T hN]
    intro x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5
    exact suff_closed T hN hP h h0 h1 h2 h3 h4 h5

end KGW.PS
