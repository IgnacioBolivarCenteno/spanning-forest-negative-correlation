import Criterion.Tilt

/-! # If the seven numbers lie in the closure of the region, all 64 coefficients are nonnegative -/

namespace KGW.PS

set_option maxRecDepth 20000

open Filter Topology

/-- A tilt of a nonnegative table is admissible, and so is every table near it. -/
theorem tl_adm (T : Table ℝ) (hN : Nn T) (hP : Pos T) (e : ℝ) (he : 0 < e) (he1 : e < 1) :
    ∃ d : ℝ, 0 < d ∧ ∀ B : Table ℝ, (∀ i, |B i - tl e T i| < d) → Adm B := by
  obtain ⟨h, h14⟩ := hN
  obtain ⟨hZ, k01, k02, k03, k12, k13, k23⟩ := hP
  have hs : 0 < 1 - e := by linarith
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  have h5 := h 5; have h6 := h 6; have h7 := h 7; have h8 := h 8; have h9 := h 9
  have h10 := h 10; have h11 := h 11; have h12 := h 12; have h13 := h 13
  have n0 : 0 ≤ tl e T 0 := by rw [tl_e0]; positivity
  have n1 : 0 ≤ tl e T 1 := by rw [tl_e1]; positivity
  have n2 : 0 ≤ tl e T 2 := by rw [tl_e2]; positivity
  have n3 : 0 ≤ tl e T 3 := by rw [tl_e3]; positivity
  have n5 : 0 ≤ tl e T 5 := by rw [tl_e5]; positivity
  have n6 : 0 ≤ tl e T 6 := by rw [tl_e6]; positivity
  have n8 : 0 ≤ tl e T 8 := by rw [tl_e8]; positivity
  have n9 : 0 ≤ tl e T 9 := by rw [tl_e9]; positivity
  have p4 : 0 < tl e T 4 := by rw [tl_e4]; positivity
  have p7 : 0 < tl e T 7 := by rw [tl_e7]; positivity
  have p10 : 0 < tl e T 10 := by rw [tl_e10]; positivity
  have p11 : 0 < tl e T 11 := by rw [tl_e11]; positivity
  have p12 : 0 < tl e T 12 := by rw [tl_e12]; positivity
  have p13 : 0 < tl e T 13 := by rw [tl_e13]; positivity
  have p14 : 0 < tl e T 14 := by rw [tl_e14]; positivity
  obtain ⟨m, hm, l4, l7, l10, l11, l12, l13, l14⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ tl e T 4 ∧ m ≤ tl e T 7 ∧
      m ≤ tl e T 10 ∧ m ≤ tl e T 11 ∧ m ≤ tl e T 12 ∧ m ≤ tl e T 13 ∧ m ≤ tl e T 14 := by
    refine ⟨min (tl e T 4) (min (tl e T 7) (min (tl e T 10) (min (tl e T 11) (min (tl e T 12) (min (tl e T 13) (tl e T 14)))))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [lt_min_iff]; exact ⟨p4, p7, p10, p11, p12, p13, p14⟩
    all_goals simp only [min_le_iff, le_refl, true_or, or_true]
  refine ⟨m/16, by positivity, fun B hB => ?_⟩
  refine Adm_mono (S := Jt (m/16)) ?_ (Adm_Jt (by positivity))
  intro i
  have hb := (abs_lt.1 (hB i)).1
  fin_cases i
  · change -(m/16) ≤ B 0; change -(m/16) < B 0 - tl e T 0 at hb; linarith only [hb, hm, n0]
  · change -(m/16) ≤ B 1; change -(m/16) < B 1 - tl e T 1 at hb; linarith only [hb, hm, n1]
  · change -(m/16) ≤ B 2; change -(m/16) < B 2 - tl e T 2 at hb; linarith only [hb, hm, n2]
  · change -(m/16) ≤ B 3; change -(m/16) < B 3 - tl e T 3 at hb; linarith only [hb, hm, n3]
  · change 15*(m/16) ≤ B 4; change -(m/16) < B 4 - tl e T 4 at hb; linarith only [hb, hm, l4]
  · change -(m/16) ≤ B 5; change -(m/16) < B 5 - tl e T 5 at hb; linarith only [hb, hm, n5]
  · change -(m/16) ≤ B 6; change -(m/16) < B 6 - tl e T 6 at hb; linarith only [hb, hm, n6]
  · change 15*(m/16) ≤ B 7; change -(m/16) < B 7 - tl e T 7 at hb; linarith only [hb, hm, l7]
  · change -(m/16) ≤ B 8; change -(m/16) < B 8 - tl e T 8 at hb; linarith only [hb, hm, n8]
  · change -(m/16) ≤ B 9; change -(m/16) < B 9 - tl e T 9 at hb; linarith only [hb, hm, n9]
  · change 15*(m/16) ≤ B 10; change -(m/16) < B 10 - tl e T 10 at hb; linarith only [hb, hm, l10]
  · change 15*(m/16) ≤ B 11; change -(m/16) < B 11 - tl e T 11 at hb; linarith only [hb, hm, l11]
  · change 15*(m/16) ≤ B 12; change -(m/16) < B 12 - tl e T 12 at hb; linarith only [hb, hm, l12]
  · change 15*(m/16) ≤ B 13; change -(m/16) < B 13 - tl e T 13 at hb; linarith only [hb, hm, l13]
  · change 15*(m/16) ≤ B 14; change -(m/16) < B 14 - tl e T 14 at hb; linarith only [hb, hm, l14]

attribute [local irreducible] ed0 ed1 ed2 ed3 ed4 ed5 Ph Bv tl inv7

theorem continuous_edAll (w0 w1 w2 w3 w4 w5 : ℝ) :
    Continuous (fun T : Table ℝ => edAll w0 w1 w2 w3 w4 w5 T) := by
  unfold edAll
  have c0 : Continuous (fun T : Table ℝ => ed0 w0 T) := continuous_ed0.comp (continuous_const.prodMk continuous_id)
  have c1 : Continuous (fun T : Table ℝ => (ed1 w1 (ed0 w0 T))) :=
    continuous_ed1.comp (continuous_const.prodMk c0)
  have c2 : Continuous (fun T : Table ℝ => (ed2 w2 (ed1 w1 (ed0 w0 T)))) :=
    continuous_ed2.comp (continuous_const.prodMk c1)
  have c3 : Continuous (fun T : Table ℝ => (ed3 w3 (ed2 w2 (ed1 w1 (ed0 w0 T))))) :=
    continuous_ed3.comp (continuous_const.prodMk c2)
  have c4 : Continuous (fun T : Table ℝ => (ed4 w4 (ed3 w3 (ed2 w2 (ed1 w1 (ed0 w0 T)))))) :=
    continuous_ed4.comp (continuous_const.prodMk c3)
  have c5 : Continuous (fun T : Table ℝ => (ed5 w5 (ed4 w4 (ed3 w3 (ed2 w2 (ed1 w1 (ed0 w0 T))))))) :=
    continuous_ed5.comp (continuous_const.prodMk c4)
  exact c5

attribute [local irreducible] edAll

theorem continuous_Ph : Continuous Ph := by
  obtain ⟨cZ, c01, c02, c03, c12, c13, c23, cH0, cH1, cH2, cH3, cL1, cL2, cL3⟩ := continuous_marg
  unfold Ph PhiP
  fun_prop

/-- Tables whose seven numbers lie in the closure of the region have `Phi ≥ 0` after any added
terminal edges. -/
theorem suff_closed (T : Table ℝ) (hN : Nn T) (hP : Pos T) (hcl : inv7 T ∈ closure Reg)
    {w0 w1 w2 w3 w4 w5 : ℝ} (g0 : 0 ≤ w0) (g1 : 0 ≤ w1) (g2 : 0 ≤ w2) (g3 : 0 ≤ w3)
    (g4 : 0 ≤ w4) (g5 : 0 ≤ w5) : 0 ≤ Ph (edAll w0 w1 w2 w3 w4 w5 T) := by
  have hc : Continuous (fun S : Table ℝ => Ph (edAll w0 w1 w2 w3 w4 w5 S)) :=
    continuous_Ph.comp (continuous_edAll w0 w1 w2 w3 w4 w5)
  have key : ∀ e : ℝ, 0 < e → e < 1 → 0 ≤ Ph (edAll w0 w1 w2 w3 w4 w5 (tl e T)) := by
    intro e he he1
    obtain ⟨hp, hi⟩ := tl_inv T hP e he
    obtain ⟨d, hd, hB⟩ := tl_adm T hN hP e he he1
    have hf : ∃ᶠ v in 𝓝 (inv7 T), v ∈ Reg := mem_closure_iff_frequently.1 hcl
    have hself : Bv (tl e T) (inv7 T) = tl e T := by rw [← hi]; exact Bv_self _ hp
    have hnear : ∀ᶠ v in 𝓝 (inv7 T), Adm (Bv (tl e T) v) := by
      have ct := (continuous_Bv (tl e T)).tendsto (inv7 T)
      rw [hself] at ct
      have : ∀ᶠ v in 𝓝 (inv7 T), dist (Bv (tl e T) v) (tl e T) < d :=
        ct (Metric.ball_mem_nhds _ hd)
      filter_upwards [this] with v hv
      refine hB _ (fun i => ?_)
      have := (dist_pi_lt_iff hd).1 hv i
      rwa [Real.dist_eq] at this
    have hfr : ∃ᶠ v in 𝓝 (inv7 T), Ph (edAll w0 w1 w2 w3 w4 w5 (Bv (tl e T) v)) ∈ Set.Ici (0:ℝ) := by
      refine (hf.and_eventually hnear).mono ?_
      rintro v ⟨hv, hA⟩
      have hr := suff_strict (Bv (tl e T) v) hA (by rw [(Bv_inv _ hp v).2]; exact hv)
        g0 g1 g2 g3 g4 g5
      exact ((Ph_pos_iff _ (hA w0 w1 w2 w3 w4 w5 g0 g1 g2 g3 g4 g5).1).2 (Omv_pos hr)).le
    have ht : Tendsto (fun v => Ph (edAll w0 w1 w2 w3 w4 w5 (Bv (tl e T) v))) (𝓝 (inv7 T))
        (𝓝 (Ph (edAll w0 w1 w2 w3 w4 w5 (tl e T)))) := by
      have := (hc.comp (continuous_Bv (tl e T))).tendsto (inv7 T)
      simp only [Function.comp, hself] at this
      exact this
    exact isClosed_Ici.mem_of_frequently_of_tendsto hfr ht
  have ht : Tendsto (fun e => Ph (edAll w0 w1 w2 w3 w4 w5 (tl e T))) (𝓝[<] 1)
      (𝓝 (Ph (edAll w0 w1 w2 w3 w4 w5 T))) := by
    have := (hc.comp (continuous_tl T)).tendsto 1
    simp only [Function.comp, tl_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with e he
  exact key e he.1 he.2

end KGW.PS
