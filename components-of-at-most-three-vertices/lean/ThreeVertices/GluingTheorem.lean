import ThreeVertices.TableProduct
import ThreeVertices.GluingStatements

/-! # The gluing theorem from its steps (step 10 of `README.md`) -/

open KGW KGW.PS ForestCorrelations Finset Matrix
open scoped Classical

namespace Three

theorem cof_mul (A B : M3) : cof (A * B) = cof A * cof B := by
  simp [cof, Matrix.adjugate_mul_distrib, Matrix.transpose_mul]

theorem cof_posDef {M : M3} (h : M.PosDef) : (cof M).PosDef := by
  have hs : M.transpose = M := by have := h.isHermitian; rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have e : cof M = M.det • M⁻¹ := by
    rw [cof, Matrix.adjugate_transpose, hs, Matrix.inv_def, smul_smul, Ring.inverse_eq_inv', mul_inv_cancel₀ h.det_pos.ne', one_smul]
  rw [e]; exact h.inv.smul h.det_pos

theorem cof_det (M : M3) : (cof M).det = M.det ^ 2 := by
  rw [cof, Matrix.det_transpose, Matrix.det_adjugate]; simp

theorem gDl_posDef {d : Dat} (h : d.B.PosDef) (j : V3) : (d.gDl j).PosDef := by
  refine h.add_posSemidef ?_
  have := Matrix.posSemidef_vecMulVec_self_star (d.B *ᵥ j)
  simpa using this

theorem fr_add (d e : Dat) (P : M3) : (d.fr P).add (e.fr P) = (d.add e).fr P := by
  simp only [Dat.fr, Dat.add, Matrix.mul_add, Matrix.add_mul]

theorem congr_posDef {M P : M3} (h : M.PosDef) (hP : 0 < P.det) : (P.transpose * M * P).PosDef := by
  have := h.conjTranspose_mul_mul_same (B := P) (Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det P).2 hP.ne'.isUnit))
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this

theorem gPsi_eq (d : Dat) (j : V3) : d.gPsi j = PsiF (d.gU j) (d.gS j) d.gr (d.gh j) (d.gka j) := rfl

section
attribute [local irreducible] Dat.gPsi PsiF Dat.gU Dat.gr Dat.gh Dat.gX

set_option maxHeartbeats 3000000 in
/-- (TV) for a retained data set, in any frame. -/
theorem tv_frame (htv : tv_st) (hcov : cov_st) {d : Dat} {j : V3} (h : d.Retained j) {P : M3} (hP : 0 < P.det) :
    (d.fr P).B.PosDef ∧ ((d.fr P).gU (P⁻¹ *ᵥ j)).PosDef ∧ (d.fr P).gTV (P⁻¹ *ᵥ j) := by
  have hB := h.1
  have hU := h.2.1
  have hc := h.2.2.1
  have hPsi := h.2.2.2
  have e := hcov d j P hP hB.det_pos.ne'
  have e2 := e.2.1
  have e3 := e.2.2.1
  have e4 := e.2.2.2
  have hB' : (d.fr P).B.PosDef := congr_posDef hB hP
  have hD := gDl_posDef hB' (P⁻¹ *ᵥ j)
  have hU' : ((d.fr P).gU (P⁻¹ *ᵥ j)).PosDef := by rw [e2]; exact hU
  have hc' : ((d.fr P).gr * (d.fr P).gS (P⁻¹ *ᵥ j) * (d.fr P).gr.transpose) 2 2 < cof ((d.fr P).gU (P⁻¹ *ᵥ j)) 2 2 := by
    rw [e3, e2]; exact hc
  have hp : 0 ≤ (d.fr P).gPsi (P⁻¹ *ᵥ j) := by
    rw [e4]; exact hPsi
  rw [gPsi_eq] at hp
  have hk : 0 < (d.fr P).gka (P⁻¹ *ᵥ j) := hD.det_pos
  have hS : ((d.fr P).gS (P⁻¹ *ᵥ j)).PosDef := cof_posDef hD
  have hd : ((d.fr P).gS (P⁻¹ *ᵥ j)).det = (d.fr P).gka (P⁻¹ *ᵥ j) ^ 2 := cof_det _
  have key : ∀ (U S r : M3) (h ka : ℝ), U.PosDef → S.PosDef → 0 < ka → S.det = ka ^ 2 →
      (r * S * r.transpose) 2 2 < cof U 2 2 → 0 ≤ PsiF U S r h ka → TV U S r h ka := htv
  clear htv
  have ht := key ((d.fr P).gU (P⁻¹ *ᵥ j)) ((d.fr P).gS (P⁻¹ *ᵥ j)) (d.fr P).gr ((d.fr P).gh (P⁻¹ *ᵥ j))
    ((d.fr P).gka (P⁻¹ *ᵥ j)) hU' hS hk hd hc' hp
  exact And.intro hB' (And.intro hU' ht)

end

theorem retained_sum (htv : tv_st) (hcv : tv_conv_st) (hfr : gframe_st) (hcov : cov_st) (hm : merge_st)
    (hg : gram_st) (d₁ d₂ : Dat) (h₁ : d₁.Retained 1) (h₂ : d₂.Retained 1) : 0 ≤ (d₁.add d₂).gPsi 1 := by
  obtain ⟨P, J, hP, hJ, hj, hM⟩ := hfr _ (gDl_posDef h₁.1 1)
  obtain ⟨b1, u1, t1⟩ := tv_frame htv hcov h₁ hP
  obtain ⟨b2, u2, t2⟩ := tv_frame htv hcov h₂ hP
  have hB : ((d₁.add d₂).B).PosDef := h₁.1.add h₂.1
  have hDl := (hcov d₁ 1 P hP h₁.1.det_pos.ne').1
  rw [hM] at hDl
  obtain ⟨hU, hT⟩ := hm (d₁.fr P) (d₂.fr P) (P⁻¹ *ᵥ 1) J ⟨hJ, hj, b1, b2, hDl⟩ u1 u2 t1 t2
  rw [← (hcov (d₁.add d₂) 1 P hP hB.det_pos.ne').2.2.2]
  rw [fr_add] at hU
  have hD := gDl_posDef (d := (d₁.add d₂).fr P) (congr_posDef hB hP) (P⁻¹ *ᵥ 1)
  refine hcv _ _ _ _ _ hU (cof_posDef hD) hD.det_pos (cof_det _) ?_
  refine hg _ _ _ ((d₁.add d₂).fr P).gX _ _ (P⁻¹ *ᵥ 1) hU (cof_posDef hD) ?_
  intro e₁ e₂ e₃ v₁ v₂ w hv₁ hv₂
  have := hT e₁ e₂ e₃ v₁ v₂ w hv₁ hv₂
  simp only [mc] at this
  rw [fr_add] at this
  exact this

section
attribute [local irreducible] dat Ph Dat.gPsi tmul

theorem glue_retained (hnf : nf_st) (hdm : dat_mul_st) (htv : tv_st) (hcv : tv_conv_st) (hfr : gframe_st)
    (hcov : cov_st) (hm : merge_st) (hg : gram_st) (T S : Tab) (hT1 : T 14 = 1) (hS1 : S 14 = 1)
    (hT : (dat T).Retained 1) (hS : (dat S).Retained 1) : 0 ≤ Ph (tmul T S) := by
  obtain ⟨h14, hd⟩ := hdm T S hT1 hS1
  have hB : ((dat T).add (dat S)).B.PosDef := hT.1.add hS.1
  have hdet := hB.det_pos
  rw [hnf _ h14 (by rw [hd]; exact hdet.ne'), hd]
  have := retained_sum htv hcv hfr hcov hm hg _ _ hT hS
  generalize ((dat T).add (dat S)).gPsi 1 = q at this ⊢
  positivity
end

attribute [local irreducible] ed0 ed1 ed2 ed3 ed4 ed5 edAll tmul

/-- Theorem 4.1, for tables with nonnegative entries. -/
theorem glue_of (hnf : nf_st) (hdm : dat_mul_st) (hr : retained_st) (htv : tv_st) (hcv : tv_conv_st)
    (hfr : gframe_st) (hcov : cov_st) (hm : merge_st) (hg : gram_st) : glue_st := by
  have key : ∀ T S : Tab, T 14 = 1 → S 14 = 1 → Good T → Good S → Good (tmul T S) := by
    intro T S hT1 hS1 hT hS
    rw [good_iff]
    refine ⟨by rw [tmul_14, hT1, hS1]; norm_num, fun v hv => ?_⟩
    have hε : ∀ ε : ℝ, 0 < ε → 0 ≤ Ph (ad (fun _ => ε) (ad (fun _ => ε) (ad v (tmul T S)))) := by
      intro ε h
      have e : ad (fun _ => ε) (ad (fun _ => ε) (ad v (tmul T S))) = tmul (ad (fun i => v i + ε) T) (ad (fun _ => ε) S) := by
        rw [tmul_ad, tmul_comm' (ad _ T) S, tmul_ad, tmul_comm' S T]
        congr 1; rw [← ad_add]; congr 1; funext i; exact add_comm _ _
      rw [e]
      exact glue_retained hnf hdm htv hcv hfr hcov hm hg _ _ (by rw [ad_14, hT1]) (by rw [ad_14, hS1])
        (hr T _ hT1 hT fun i => add_pos_of_nonneg_of_pos (hv i) h) (hr S _ hS1 hS fun _ => h)
    have hc : Continuous fun ε : ℝ => Ph (ad (fun _ => ε) (ad (fun _ => ε) (ad v (tmul T S)))) := by
      refine continuous_Ph.comp ?_
      show Continuous fun ε : ℝ => edAll ε ε ε ε ε ε (edAll ε ε ε ε ε ε (ad v (tmul T S)))
      exact continuous_edAll_w continuous_id continuous_id continuous_id continuous_id continuous_id continuous_id
        (continuous_edAll_w continuous_id continuous_id continuous_id continuous_id continuous_id continuous_id
          continuous_const)
    have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    have h0 : ad (fun _ => (0:ℝ)) (ad (fun _ => 0) (ad v (tmul T S))) = ad v (tmul T S) := by
      rw [show (fun _ : Fin 6 => (0:ℝ)) = 0 from rfl, ad_zero, ad_zero]
    rw [h0] at ht
    exact ge_of_tendsto ht (Filter.eventually_of_mem self_mem_nhdsWithin fun ε h => hε ε h)
  intro T S _ _ hT hS
  have hT' := inv_pos.2 hT.1
  have hS' := inv_pos.2 hS.1
  have := key ((T 14)⁻¹ • T) ((S 14)⁻¹ • S) (inv_mul_cancel₀ hT.1.ne') (inv_mul_cancel₀ hS.1.ne')
    (hT.smul hT') (hS.smul hS')
  rw [tmul_smul'] at this
  exact (good_smul_iff (mul_pos hT' hS')).1 this

end Three
