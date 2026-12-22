import ThreeVertices.Statements

/-! # Elementary facts about good tables (Lemma 2.4) -/

open KGW KGW.PS ForestCorrelations Finset
open scoped Classical

namespace Three

set_option maxRecDepth 20000

theorem ad_add (v w : Fin 6 → ℝ) (T : Tab) : ad (v + w) T = ad v (ad w T) := by
  simp only [ad, Pi.add_apply]; exact edAll_add _ _ _ _ _ _ _ _ _ _ _ _ T

theorem ad_zero (T : Tab) : ad 0 T = T := edAll_zero T

theorem ad_14 (v : Fin 6 → ℝ) (T : Tab) : ad v T 14 = T 14 := by
  simp [ad, edAll, ed0, ed1, ed2, ed3, ed4, ed5]

theorem good_iff (T : Tab) : Good T ↔ 0 < T 14 ∧ ∀ v : Fin 6 → ℝ, (∀ i, 0 ≤ v i) → 0 ≤ Ph (ad v T) := by
  refine and_congr_right fun _ => ⟨fun h v hv => h _ _ _ _ _ _ (hv 0) (hv 1) (hv 2) (hv 3) (hv 4) (hv 5), ?_⟩
  intro h x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5
  exact h ![x0, x1, x2, x3, x4, x5] (by intro i; fin_cases i <;> assumption)

theorem Good.pos {T : Tab} (h : Good T) : 0 < T 14 := h.1

theorem Good.ph_nonneg {T : Tab} (h : Good T) : 0 ≤ Ph T := by
  have := ((good_iff T).1 h).2 0 (fun _ => le_refl _); rwa [ad_zero] at this

/-- Lemma 2.4(b), first part. -/
theorem Good.add_edges {T : Tab} (h : Good T) {v : Fin 6 → ℝ} (hv : ∀ i, 0 ≤ v i) : Good (ad v T) := by
  rw [good_iff] at h ⊢
  refine ⟨by rw [ad_14]; exact h.1, fun u hu => ?_⟩
  rw [← ad_add]; exact h.2 _ fun i => add_nonneg (hu i) (hv i)

theorem Good.smul {T : Tab} (h : Good T) {c : ℝ} (hc : 0 < c) : Good (c • T) := by
  rw [good_iff] at h ⊢
  refine ⟨mul_pos hc h.1, fun u hu => ?_⟩
  have e : Three.ad u (c • T) = fun i => c * Three.ad u T i := edAll_smul c _ _ _ _ _ _ T
  rw [e, Ph_smul]; exact mul_nonneg (by positivity) (h.2 u hu)

theorem good_smul_iff {T : Tab} {c : ℝ} (hc : 0 < c) : Good (c • T) ↔ Good T := by
  refine ⟨fun h => ?_, fun h => h.smul hc⟩
  have := h.smul (inv_pos.2 hc); rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at this

theorem continuous_ad (v : Fin 6 → ℝ) : Continuous (ad v) := continuous_edAll _ _ _ _ _ _

/-- Lemma 2.4(c). -/
theorem good_of_closure {T : Tab} (h : T ∈ closure {S : Tab | Good S}) (h14 : 0 < T 14) : Good T := by
  rw [good_iff]
  refine ⟨h14, fun v hv => ?_⟩
  have hc : IsClosed {S : Tab | 0 ≤ Ph (ad v S)} :=
    isClosed_le continuous_const (continuous_Ph.comp (continuous_ad v))
  exact closure_minimal (fun S hS => ((good_iff S).1 hS).2 v hv) hc h

/-- Lemma 2.4(c) along a filter: a limit of good tables with positive entry 14 is good. -/
theorem good_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → Tab} {T : Tab}
    (hf : Filter.Tendsto f l (nhds T)) (hg : ∀ᶠ i in l, Good (f i)) (h14 : 0 < T 14) : Good T :=
  good_of_closure (mem_closure_of_tendsto hf hg) h14

/-- A family continuous in one parameter, good for small positive values, is good at 0. -/
theorem good_of_small {f : ℝ → Tab} (hf : ContinuousAt f 0) (hg : ∀ ε : ℝ, 0 < ε → Good (f ε))
    (h14 : 0 < f 0 14) : Good (f 0) := by
  have : Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds (f 0)) := hf.mono_left nhdsWithin_le_nhds
  exact good_of_tendsto this (Filter.eventually_of_mem self_mem_nhdsWithin fun ε h => hg ε h) h14

theorem Ry_zero : (Ry 0 0 0 0 0 0 0 0 : Tab) = one := by
  funext k; fin_cases k <;> simp [Ry, one]

theorem edAll_one (t : ℝ) : edAll t t t t t t one =
    ![16*t^3, 3*t^2, 3*t^2, t^2, t, 3*t^2, t^2, t, t^2, 3*t^2, t, t, t, t, 1] := by
  funext k; fin_cases k <;> simp [edAll, ed0, ed1, ed2, ed3, ed4, ed5, one] <;> ring

/-- The case of equation (3.4) with one parameter. -/
theorem Ph_edAll_one (t : ℝ) : Ph (edAll t t t t t t one) = 4 * t ^ 6 := by
  rw [edAll_one]
  simp only [Ph, PhiP, Zt_eq, P01, P02, P03, P12, P13, P23, H0, H1, H2, H3, L1, L2, L3, Wt, F1, F2, F3,
    Matrix.cons_val]
  ring

attribute [local irreducible] ed0 ed1 ed2 ed3 ed4 ed5 edAll Ph inv7

theorem Nn_one : Nn one := ⟨fun i => by unfold one; split_ifs <;> norm_num, by simp [one]⟩

theorem good_one : Good one := by
  have key : ∀ ε : ℝ, 0 < ε → Good (edAll ε ε ε ε ε ε one) := by
    intro ε hε
    have hN : Nn (edAll ε ε ε ε ε ε one) := (Nn_edAll Nn_one hε.le hε.le hε.le hε.le hε.le hε.le).1
    have hR : inv7 (edAll ε ε ε ε ε ε one) ∈ Reg := by
      rw [← Ry_zero]; apply base_reg ε hε; rw [Ry_zero, Ph_edAll_one]; positivity
    have e := edAll_one ε
    have hP : Pos (edAll ε ε ε ε ε ε one) := by
      refine ⟨Zt_pos hN, ?_⟩
      rw [e]; simp only [P01, P02, P03, P12, P13, P23, Matrix.cons_val]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> positivity
    exact ⟨hN.2, fun x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5 =>
      suff_closed _ hN hP (subset_closure hR) h0 h1 h2 h3 h4 h5⟩
  have hc : Continuous fun ε : ℝ => edAll ε ε ε ε ε ε one :=
    continuous_edAll_w continuous_id continuous_id continuous_id continuous_id continuous_id
      continuous_id continuous_const
  have h := good_of_small (f := fun ε : ℝ => edAll ε ε ε ε ε ε one) hc.continuousAt key
    (by simp only [edAll_zero]; simp [one])
  simpa only [edAll_zero] using h

theorem ph_pos_of_unit {S : Tab} (hF : NN (Fw S)) (h1 : S 14 = 1) {v : Fin 6 → ℝ} (hv : ∀ i, 0 < v i) :
    0 < Ph (ad v S) := by
  obtain ⟨y0, y1, y2, y3, y5, y6, y8, y9, hR⟩ := R0_eq S h1
  obtain ⟨C, hC⟩ := diag_pos (fun _ => Fw (Ry y0 y1 y2 y3 y5 y6 y8 y9)) (fun _ => MA_Fw _)
    (fun _ _ _ _ _ _ => continuous_const) (fun _ => top4 _ _ _ _ _ _ _ _)
  let t : ℝ := |C| + 1 + |S 4| + |S 7| + |S 11| + |S 10| + |S 12| + |S 13|
  have t1 : 1 ≤ t := by simp only [t]; linarith [abs_nonneg C, abs_nonneg (S 4), abs_nonneg (S 7), abs_nonneg (S 11), abs_nonneg (S 10), abs_nonneg (S 12), abs_nonneg (S 13)]
  have tC : C ≤ t := by simp only [t]; linarith [le_abs_self C, abs_nonneg (S 4), abs_nonneg (S 7), abs_nonneg (S 11), abs_nonneg (S 10), abs_nonneg (S 12), abs_nonneg (S 13)]
  have h0 := hC t t1 tC 0 (Set.left_mem_Icc.2 zero_le_one)
  have e : edAll (t - S 4) (t - S 7) (t - S 11) (t - S 10) (t - S 12) (t - S 13) S
      = edAll t t t t t t (Ry y0 y1 y2 y3 y5 y6 y8 y9) := by
    rw [← hR, ← edAll_add]; simp only [sub_eq_add_neg]
  have h2 : 0 < Fw S (t - S 4) (t - S 7) (t - S 11) (t - S 10) (t - S 12) (t - S 13) := by
    unfold Fw at h0 ⊢; rw [e]; exact h0
  refine MA_strict (Fw S) (MA_Fw S) hF _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
    (hv 0) (hv 1) (hv 2) (hv 3) (hv 4) (hv 5) h2
  all_goals simp only [t]; linarith [abs_nonneg C, abs_nonneg (S 4), abs_nonneg (S 7), abs_nonneg (S 11), abs_nonneg (S 10), abs_nonneg (S 12), abs_nonneg (S 13), le_abs_self (S 4), le_abs_self (S 7), le_abs_self (S 11), le_abs_self (S 10), le_abs_self (S 12), le_abs_self (S 13)]

/-- Lemma 2.4(b), last part: `Ph > 0` after all six terminal edges are added. -/
theorem Good.ph_ad_pos {T : Tab} (h : Good T) {v : Fin 6 → ℝ} (hv : ∀ i, 0 < v i) : 0 < Ph (ad v T) := by
  have hc : 0 < (T 14)⁻¹ := inv_pos.2 h.1
  have h2 := ph_pos_of_unit (h.smul hc).2 (inv_mul_cancel₀ h.1.ne') hv
  have e : Three.ad v ((T 14)⁻¹ • T) = fun i => (T 14)⁻¹ * Three.ad v T i := edAll_smul _ _ _ _ _ _ _ T
  rw [e, Ph_smul] at h2
  exact pos_of_mul_pos_right h2 (by positivity)

/-- Goodness is the 64 signs, for nonnegative tables. -/
theorem good_iff_allSigns {T : Tab} (hN : Nn T) : Good T ↔ AllSigns T :=
  ⟨fun h => (allSigns_iff T hN).2 h.2, fun h => ⟨hN.2, (allSigns_iff T hN).1 h⟩⟩

theorem Nn_ad {T : Tab} (hN : Nn T) {v : Fin 6 → ℝ} (hv : ∀ i, 0 ≤ v i) : Nn (ad v T) :=
  (Nn_edAll hN (hv 0) (hv 1) (hv 2) (hv 3) (hv 4) (hv 5)).1

theorem tmul_nn {T S : Tab} (hT : Nn T) (hS : Nn S) : Nn (tmul T S) := by
  constructor
  · intro k
    unfold tmul
    apply List.sum_nonneg
    intro x hx
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx
    exact mul_nonneg (hT.1 _) (hS.1 _)
  · have : tmul T S 14 = T 14 * S 14 := by simp [tmul, mulList, at15]
    rw [this]; exact mul_pos hT.2 hS.2

end Three
