import ThreeVertices.CubeStatements
import ThreeVertices.GluingStatements
import ThreeVertices.TableProduct
import ThreeVertices.Path.RegularLimits

/-!
# The path lemma and the pendant move (step 4 of `README.md`)

`path_pf` is Corollary 3.6 for real tables, `sum_nonneg_pf` the last part of Lemma 3.2 and `pendant_pf` Lemma 6.2.
-/

open KGW KGW.PS ForestCorrelations Finset Matrix
open scoped Classical

namespace Three
universe u v

namespace PathAux
open Filter Topology

set_option maxRecDepth 20000

/-! ## Permutations of the terminals -/

theorem permT_14 (σ : Equiv.Perm (Fin 4)) (T : Tab) : permT σ T 14 = T 14 := by
  have e : ∀ a, rep 14 a = a := by decide
  have h : ∀ a b : Fin 4, a ≠ b → σ.symm a ≠ σ.symm b := fun a b hab h => hab (σ.symm.injective h)
  have : patl id (rep 14 ∘ σ.symm) = 14 := by
    unfold patl
    simp only [id, Function.comp, e]
    simp only [h 0 1 (by decide), h 0 2 (by decide), h 0 3 (by decide), h 1 2 (by decide), h 1 3 (by decide),
      h 2 3 (by decide)]
    rfl
  unfold permT; rw [this]

theorem permT_cont (σ : Equiv.Perm (Fin 4)) : Continuous (permT σ) :=
  continuous_pi fun _ => continuous_apply _

/-- `tau i` moves the edge number `i` to the edge 12. -/
def tau : Fin 6 → Equiv.Perm (Fin 4) :=
  ![Equiv.swap 0 2, Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 2 3, 1, Equiv.swap 2 3, Equiv.swap 1 3]

theorem permT_eq (σ : Equiv.Perm (Fin 4)) (p : Fin 15 → Fin 15) (h : ∀ k, patl id (rep k ∘ σ.symm) = p k) (T : Tab) :
    permT σ T = fun k => T (p k) := by funext k; unfold permT; rw [h]

theorem t0 (T : Tab) : permT (tau 0) T = ![T 0, T 1, T 9, T 8, T 10, T 5, T 6, T 7, T 3, T 2, T 4, T 13, T 12, T 11, T 14] := by
  rw [permT_eq _ ![0, 1, 9, 8, 10, 5, 6, 7, 3, 2, 4, 13, 12, 11, 14] (by decide)]; funext k; fin_cases k <;> rfl
theorem t1 (T : Tab) : permT (tau 1) T = ![T 0, T 1, T 2, T 3, T 4, T 9, T 8, T 10, T 6, T 5, T 7, T 12, T 11, T 13, T 14] := by
  rw [permT_eq _ ![0, 1, 2, 3, 4, 9, 8, 10, 6, 5, 7, 12, 11, 13, 14] (by decide)]; funext k; fin_cases k <;> rfl
theorem t2 (T : Tab) : permT (tau 2) T = ![T 0, T 2, T 1, T 3, T 4, T 9, T 6, T 12, T 8, T 5, T 11, T 10, T 7, T 13, T 14] := by
  rw [permT_eq _ ![0, 2, 1, 3, 4, 9, 6, 12, 8, 5, 11, 10, 7, 13, 14] (by decide)]; funext k; fin_cases k <;> rfl
theorem t3 (T : Tab) : permT (tau 3) T = ![T 0, T 1, T 2, T 3, T 4, T 5, T 6, T 7, T 8, T 9, T 10, T 11, T 12, T 13, T 14] := by
  rw [permT_eq _ ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (by decide)]; funext k; fin_cases k <;> rfl
theorem t4 (T : Tab) : permT (tau 4) T = ![T 0, T 2, T 1, T 3, T 4, T 5, T 8, T 11, T 6, T 9, T 12, T 7, T 10, T 13, T 14] := by
  rw [permT_eq _ ![0, 2, 1, 3, 4, 5, 8, 11, 6, 9, 12, 7, 10, 13, 14] (by decide)]; funext k; fin_cases k <;> rfl
theorem t5 (T : Tab) : permT (tau 5) T = ![T 0, T 5, T 2, T 8, T 11, T 1, T 6, T 7, T 3, T 9, T 13, T 4, T 12, T 10, T 14] := by
  rw [permT_eq _ ![0, 5, 2, 8, 11, 1, 6, 7, 3, 9, 13, 4, 12, 10, 14] (by decide)]; funext k; fin_cases k <;> rfl

/-- A single edge of weight `s`. -/
def sg (i : Fin 6) (s : ℝ) : Fin 6 → ℝ := fun k => if k = i then s else 0

theorem ad_sg (i : Fin 6) (s : ℝ) (T : Tab) :
    ad (sg i s) T = ![ed0 s T, ed1 s T, ed2 s T, ed3 s T, ed4 s T, ed5 s T] i := by
  fin_cases i <;> simp [ad, edAll, sg, ed0_zero, ed1_zero, ed2_zero, ed3_zero, ed4_zero, ed5_zero]

theorem ad_12 (s : ℝ) (T : Tab) : ad ![0, 0, 0, s, 0, 0] T = ed3 s T := by
  simp [ad, edAll, ed0_zero, ed1_zero, ed2_zero, ed4_zero, ed5_zero]

theorem perm_edge (i : Fin 6) (s : ℝ) (T : Tab) :
    permT (tau i) (ad (sg i s) T) = ad ![0, 0, 0, s, 0, 0] (permT (tau i) T) := by
  rw [ad_12, ad_sg]
  fin_cases i
  · show permT (tau 0) (ed0 s T) = ed3 s (permT (tau 0) T)
    rw [t0, t0]; simp only [ed0, ed3, Matrix.cons_val]
    repeat refine congrArg₂ Matrix.vecCons (by ring) ?_
    rfl
  · show permT (tau 1) (ed1 s T) = ed3 s (permT (tau 1) T)
    rw [t1, t1]; simp only [ed1, ed3, Matrix.cons_val]
    repeat refine congrArg₂ Matrix.vecCons (by ring) ?_
    rfl
  · show permT (tau 2) (ed2 s T) = ed3 s (permT (tau 2) T)
    rw [t2, t2]; simp only [ed2, ed3, Matrix.cons_val]
    repeat refine congrArg₂ Matrix.vecCons (by ring) ?_
    rfl
  · show permT (tau 3) (ed3 s T) = ed3 s (permT (tau 3) T)
    rw [t3, t3]; simp only [ed3, Matrix.cons_val]
  · show permT (tau 4) (ed4 s T) = ed3 s (permT (tau 4) T)
    rw [t4, t4]; simp only [ed4, ed3, Matrix.cons_val]
  · show permT (tau 5) (ed5 s T) = ed3 s (permT (tau 5) T)
    rw [t5, t5]; simp only [ed5, ed3, Matrix.cons_val]
    repeat refine congrArg₂ Matrix.vecCons (by ring) ?_
    rfl

theorem ad_split (v : Fin 6 → ℝ) (T : Tab) : ad v T = ad (sg 0 (v 0)) (ad (sg 1 (v 1)) (ad (sg 2 (v 2))
    (ad (sg 3 (v 3)) (ad (sg 4 (v 4)) (ad (sg 5 (v 5)) T))))) := by
  rw [← ad_add, ← ad_add, ← ad_add, ← ad_add, ← ad_add]
  congr 1
  funext k; fin_cases k <;> simp [sg]

/-! ## Tables regular at all pivots -/

section
attribute [local irreducible] Ph dat ad permT

/-- Regular in every labelling of the terminals. -/
def Q (T : Tab) : Prop := ∀ σ, Rg (dat (permT σ T))

theorem Q_path (h_nf : nf_st) (h_perm : perm_st) {γ : ℝ → Tab} (hγ : ContinuousOn γ (Set.Icc 0 1))
    (h1 : ∀ s ∈ Set.Icc (0:ℝ) 1, γ s 14 = 1) (hP : ∀ s ∈ Set.Icc (0:ℝ) 1, 0 < Ph (γ s)) {a b : ℝ}
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) (h : Q (γ a)) : Q (γ b) := by
  refine path_inv (C := Q) (fun T hT => ?_) (fun l _ f T hf hi ht hp σ => ?_) hγ h1 hP ha hb h
  · exact eventually_all.2 fun σ => ((permT_cont σ).tendsto T).eventually (Rg_open (hT σ))
  · refine Rg_lim h_nf (((permT_cont σ).tendsto T).comp hf) (hi.mono fun i hi => ⟨?_, hi.2 σ⟩) ?_ ?_
    · show permT σ (f i) 14 = 1
      rw [permT_14]; exact hi.1
    · rw [permT_14]; exact ht
    · rw [(h_perm σ T).1]; exact hp

theorem Q_edge (h_nf : nf_st) (h_perm : perm_st) (i : Fin 6) {s : ℝ} (hs : 0 ≤ s) {T : Tab}
    (h : T 14 = 1 ∧ 0 < Ph T ∧ Q T) : ad (sg i s) T 14 = 1 ∧ 0 < Ph (ad (sg i s) T) ∧ Q (ad (sg i s) T) := by
  obtain ⟨h1, hP, hQ⟩ := h
  have pos : ∀ r : ℝ, 0 ≤ r → 0 < Ph (ad (sg i r) T) := by
    intro r hr
    rw [← (h_perm (tau i) _).1, perm_edge]
    exact Rg_edge h_nf (by rw [permT_14, h1]) (by rw [(h_perm (tau i) T).1]; exact hP) (hQ (tau i)) hr
  refine ⟨by rw [ad_14, h1], pos s hs, ?_⟩
  have e : ∀ r : ℝ, (fun k => (0 : Fin 6 → ℝ) k + r * sg i s k) = sg i (r * s) := by
    intro r; funext k; unfold sg; split_ifs <;> simp
  have := Q_path h_nf h_perm (γ := fun r => ad (fun k => (0 : Fin 6 → ℝ) k + r * sg i s k) T)
    (ad_path_cont _ _ T).continuousOn (fun r _ => by rw [ad_14, h1])
    (fun r hr => by rw [e]; exact pos _ (mul_nonneg hr.1 hs)) (a := 0) (b := 1) (by simp) (by simp) (by
      rw [e, zero_mul]
      have : sg i 0 = 0 := by funext k; unfold sg; split_ifs <;> rfl
      rw [this, ad_zero]; exact hQ)
  have h2 : Q (ad (fun k => (0 : Fin 6 → ℝ) k + 1 * sg i s k) T) := this
  rwa [e, one_mul] at h2

theorem Q_good (h_nf : nf_st) (h_perm : perm_st) {T : Tab} (h1 : T 14 = 1) (hP : 0 < Ph T) (hQ : Q T) : Good T := by
  rw [good_iff]
  refine ⟨by rw [h1]; exact one_pos, fun v hv => ?_⟩
  rw [ad_split]
  exact (Q_edge h_nf h_perm 0 (hv 0) (Q_edge h_nf h_perm 1 (hv 1) (Q_edge h_nf h_perm 2 (hv 2) (Q_edge h_nf h_perm 3 (hv 3)
    (Q_edge h_nf h_perm 4 (hv 4) (Q_edge h_nf h_perm 5 (hv 5) ⟨h1, hP, hQ⟩)))))).2.1.le

theorem good_Q (h_nf : nf_st) (h_perm : perm_st) {T : Tab} (h1 : T 14 = 1) (hP : 0 < Ph T) (hG : Good T) : Q T := by
  intro σ
  exact good_Rg h_nf (by rw [permT_14, h1]) ((h_perm σ T).2.2 hG) (by rw [(h_perm σ T).1]; exact hP)

theorem Ph_sm (c : ℝ) (T : Tab) : Ph (c • T) = c ^ 5 * Ph T := Ph_smul c T

theorem path1 (h_nf : nf_st) (h_perm : perm_st) : path_st := by
  intro T hc h14 hP hG s hs
  have hinv : ∀ s ∈ Set.Icc (0:ℝ) 1, 0 < (T s 14)⁻¹ := fun s hs => inv_pos.2 (h14 s hs)
  have h0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := by simp
  have n1 : ∀ s ∈ Set.Icc (0:ℝ) 1, ((T s 14)⁻¹ • T s) 14 = 1 := fun s hs => inv_mul_cancel₀ (h14 s hs).ne'
  have n2 : ∀ s ∈ Set.Icc (0:ℝ) 1, 0 < Ph ((T s 14)⁻¹ • T s) := by
    intro s hs; rw [Ph_sm]; exact mul_pos (pow_pos (hinv s hs) 5) (hP s hs)
  have hcont : ContinuousOn (fun s => (T s 14)⁻¹ • T s) (Set.Icc 0 1) := by
    have h : ContinuousOn (fun s => T s 14) (Set.Icc 0 1) := (continuous_apply (14 : Fin 15)).comp_continuousOn hc
    exact (h.inv₀ fun s hs => (h14 s hs).ne').smul hc
  have hQ := Q_path h_nf h_perm hcont n1 n2 h0 hs (good_Q h_nf h_perm (n1 0 h0) (n2 0 h0) (hG.smul (hinv 0 h0)))
  exact (good_smul_iff (hinv s hs)).1 (Q_good h_nf h_perm (n1 s hs) (n2 s hs) hQ)

end

/-! ## The pendant move -/

theorem iso0_14 (T : Tab) : iso0 T 14 = T 4 + T 7 + T 11 + T 14 := rfl

theorem iso0_cont : Continuous iso0 := by
  refine continuous_pi fun k => ?_
  have t : ∀ k : Fin 15, Continuous fun T : Tab => T k := fun k => continuous_apply k
  have h0 := t 0; have h1 := t 1; have h2 := t 2; have h3 := t 3; have h4 := t 4; have h5 := t 5; have h6 := t 6
  have h7 := t 7; have h8 := t 8; have h9 := t 9; have h10 := t 10; have h11 := t 11; have h12 := t 12; have h13 := t 13
  have h14 := t 14
  clear t
  fin_cases k <;> simp [iso0] <;> fun_prop

section
attribute [local irreducible] Ph ad iso0

theorem pendant_strict (h_path : path_st) (h_iso : iso_scale_st) {T : Tab} {e : ℝ} (hN : Nn T) (hG : Good T) (hP : 0 < Ph T)
    (he : 0 < e) : Good (iso0 T + e • T) := by
  have h14 := hN.2
  have hi : 0 < iso0 T 14 := by
    rw [iso0_14]; have := hN.1 4; have := hN.1 7; have := hN.1 11; linarith
  have hmu : ∀ s ∈ Set.Icc (0:ℝ) 1, 0 < 1 + s * (e - 1) := by
    intro s hs
    have h1 : 0 ≤ s * e := mul_nonneg hs.1 he.le
    rcases hs.2.eq_or_lt with h | h
    · rw [h]; linarith
    · nlinarith
  have := h_path (fun s => (1 + s * e) • iso0 T + (1 + s * (e - 1)) • (T - iso0 T)) (by fun_prop) (fun s hs => by
      have h1 := hmu s hs
      show 0 < (1 + s * e) * iso0 T 14 + (1 + s * (e - 1)) * (T 14 - iso0 T 14)
      have : (1 + s * e) * iso0 T 14 + (1 + s * (e - 1)) * (T 14 - iso0 T 14) = s * iso0 T 14 + (1 + s * (e - 1)) * T 14 := by ring
      rw [this]
      have := mul_nonneg hs.1 hi.le
      have := mul_pos h1 h14
      linarith) (fun s hs => by
      have h1 := hmu s hs
      have h2 : 0 < 1 + s * e := by have := mul_nonneg hs.1 he.le; linarith
      show 0 < Ph ((1 + s * e) • iso0 T + (1 + s * (e - 1)) • (T - iso0 T))
      rw [h_iso]; positivity) (by
      have : (1 + 0 * e) • iso0 T + (1 + 0 * (e - 1)) • (T - iso0 T) = T := by simp
      show Good ((1 + 0 * e) • iso0 T + (1 + 0 * (e - 1)) • (T - iso0 T))
      rw [this]; exact hG) 1 (by simp)
  have e1 : (1 + 1 * e) • iso0 T + (1 + 1 * (e - 1)) • (T - iso0 T) = iso0 T + e • T := by
    funext k; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  exact e1 ▸ this

theorem ad_c_cont (T : Tab) : Continuous fun ε : ℝ => ad (fun _ => ε) T := by
  simp only [ad]
  exact continuous_edAll_w continuous_id continuous_id continuous_id continuous_id continuous_id continuous_id continuous_const

theorem pendant1 (h_path : path_st) (h_iso : iso_scale_st) : pendant_st := by
  intro T e hN hG he
  have h14 := hN.2
  have a0 : ad (fun _ => (0:ℝ)) T = T := ad_zero T
  have step : ∀ ε : ℝ, 0 < ε → Good (iso0 (ad (fun _ => ε) T) + (e + ε) • ad (fun _ => ε) T) := by
    intro ε hε
    have n1 : Nn (ad (fun _ => ε) T) := Nn_ad hN fun _ => hε.le
    have n2 : Good (ad (fun _ => ε) T) := hG.add_edges fun _ => hε.le
    have n3 : 0 < Ph (ad (fun _ => ε) T) := hG.ph_ad_pos fun _ => hε
    exact pendant_strict h_path h_iso n1 n2 n3 (by linarith)
  have hc : Continuous fun ε : ℝ => iso0 (ad (fun _ => ε) T) + (e + ε) • ad (fun _ => ε) T :=
    (iso0_cont.comp (ad_c_cont T)).add ((continuous_const.add continuous_id).smul (ad_c_cont T))
  have hp : 0 < (iso0 T + e • T) 14 := by
    show 0 < iso0 T 14 + e * T 14
    rw [iso0_14]
    have := hN.1 4; have := hN.1 7; have := hN.1 11
    have := mul_nonneg he h14.le
    linarith
  have h0 : iso0 (ad (fun _ => (0:ℝ)) T) + (e + 0) • ad (fun _ => (0:ℝ)) T = iso0 T + e • T := by rw [a0, add_zero]
  have := good_of_small (f := fun ε : ℝ => iso0 (ad (fun _ => ε) T) + (e + ε) • ad (fun _ => ε) T) hc.continuousAt step
    (by show 0 < (iso0 (ad (fun _ => (0:ℝ)) T) + (e + 0) • ad (fun _ => (0:ℝ)) T) 14; rw [h0]; exact hp)
  exact h0 ▸ this

end
end PathAux

open PathAux

theorem sum_nonneg_pf (h_nf : nf_st) : sum_nonneg_st := by
  intro T hG
  have hc := inv_pos.2 hG.1
  have h := sum_nn1 h_nf (T := (T 14)⁻¹ • T) (inv_mul_cancel₀ hG.1.ne') (hG.smul hc)
  simp only [Pi.smul_apply, smul_eq_mul] at h
  rw [← mul_add, ← mul_add] at h
  exact nonneg_of_mul_nonneg_right h hc

theorem path_pf (h_nf : nf_st) (h_perm : perm_st) : path_st := path1 h_nf h_perm

theorem pendant_pf (h_path : path_st) (h_iso : iso_scale_st) : pendant_st := pendant1 h_path h_iso

end Three
