import Mathlib
import Full.Expand
import Full.Ineq1
import USF.ClassAbs
import ForestCorrelations.Edge.Disjoint
import ForestCorrelations.Edge.Incident
import ForestCorrelations.Edge.Degenerate

/-!
# The 76/75 bound for edge correlations in weighted random spanning forests

`edge_bound_7675`: for every finite loopless multigraph (`Network V E` of forest-correlations,
parallel edges allowed as distinct labels), nonnegative weights and distinct edges `e, f`,
`P(e, f ∈ F) ≤ (76/75) P(e ∈ F) P(f ∈ F)`.

The case split is that of their Theorem 1.2 (`Main/EdgeBoundProof.lean`): a zero weight or a
parallel pair gives joint probability `0`; edges with a common end are negatively correlated
(their `edge_negative_of_incident`); for disjoint ends the bound comes from
`class_bound_Wm`, i.e. from the certificate of the note through `class_7675_abs`, with the class
weights of the forests avoiding `e` and `f` (weights of `e, f` set to `0`).
-/

open Finset Function ForestCorrelations USF
open scoped Classical

namespace Full

universe u v
variable {V : Type u} {E : Type v} (G : Network V E)

/-- Terminals in the order `(c, d, a, b)`. -/
def Tsw (T : Fin 4 → V) : Fin 4 → V := T ∘ (![2, 3, 0, 1] : Fin 4 → Fin 4)

theorem pi6_invol : ∀ k, pi6 (pi6 k) = k := by decide

theorem bitsF_sw (T : Fin 4 → V) (F : Finset E) :
    bitsF G (Tsw T) F = (bitsF G T F).image pi6 := by
  ext k
  rw [mem_bitsF, Finset.mem_image]
  constructor
  · intro h
    refine ⟨pi6 k, ?_, pi6_invol k⟩
    rw [mem_bitsF]
    fin_cases k <;> simp [Tsw, pi6, gp4] at h ⊢ <;> first | exact h | exact conn_symm G h
  · rintro ⟨j, hj, rfl⟩
    rw [mem_bitsF] at hj
    fin_cases j <;> simp [Tsw, pi6, gp4] at hj ⊢ <;> first | exact hj | exact conn_symm G hj

theorem image_pi6_iff (X S : Finset (Fin 6)) : X.image pi6 = S ↔ X = S.image pi6 := by
  have : pi6 ∘ pi6 = id := funext pi6_invol
  constructor
  · rintro rfl
    rw [Finset.image_image, this, Finset.image_id]
  · rintro rfl
    rw [Finset.image_image, this, Finset.image_id]

theorem Wm_sw [Fintype E] (w : E → ℝ) (T : Fin 4 → V) (S : Finset (Fin 6)) :
    Wm G w (Tsw T) S = Wm G w T (S.image pi6) := by
  unfold Wm
  apply mass_congr
  intro F _
  rw [bitsF_sw, image_pi6_iff]

/-- **The 76/75 bound in class weights** for edges `e, f` with four distinct ends. -/
theorem class_bound_Wm [Fintype V] [Fintype E] (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (e f : E)
    (h : [G.src e, G.dst e, G.src f, G.dst f].Nodup) :
    let W := Wm G w ![G.src e, G.dst e, G.src f, G.dst f]
    nW W * uW W ≤ 76 / 75 * AW W * BW W := by
  intro W
  set T : Fin 4 → V := ![G.src e, G.dst e, G.src f, G.dst f] with hT
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ :
      G.src e ≠ G.dst e ∧ G.src e ≠ G.src f ∧ G.src e ≠ G.dst f ∧ G.dst e ≠ G.src f ∧
        G.dst e ≠ G.dst f ∧ G.src f ≠ G.dst f := by
    simpa [and_assoc] using h
  have hTinj : Injective T := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [T, Ne.symm hab, Ne.symm hac, Ne.symm had, Ne.symm hbc, Ne.symm hbd, Ne.symm hcd]
  have hsw : Tsw T = ![G.src f, G.dst f, G.src e, G.dst e] := by
    funext i
    fin_cases i <;> rfl
  have h' : [G.src f, G.dst f, G.src e, G.dst e].Nodup := by
    simp [hab, hac, had, hbc, hbd, hcd, Ne.symm hab, Ne.symm hac, Ne.symm had, Ne.symm hbc,
      Ne.symm hbd, Ne.symm hcd]
  set W' := Wm G w (Tsw T) with hW'def
  have hW' : ∀ S, W' S = W (S.image pi6) := fun S => Wm_sw G w T S
  have h1B : uW W * W (insert 0 ∅) + (W ∅ + (W (insert 2 ∅) + W (insert 3 ∅))) *
      (W ∅ + (W (insert 4 ∅) + W (insert 5 ∅))) ≤ BW W * W ∅ :=
    ineq1_Wm G w hw f (a := G.src e) (b := G.dst e) h
  have h1A' : uW W' * W' (insert 0 ∅) + (W' ∅ + (W' (insert 2 ∅) + W' (insert 3 ∅))) *
      (W' ∅ + (W' (insert 4 ∅) + W' (insert 5 ∅))) ≤ BW W' * W' ∅ := by
    rw [hW'def, hsw]
    exact ineq1_Wm G w hw e (a := G.src f) (b := G.dst f) h'
  have h1A : uW W * W (insert 1 ∅) + (W ∅ + (W (insert 2 ∅) + W (insert 4 ∅))) *
      (W ∅ + (W (insert 3 ∅) + W (insert 5 ∅))) ≤ AW W * W ∅ := by
    simp only [uW, BW, hW', i_full, i_024, i_035, i_123, i_145, i_01, i_25, i_34, i_0, i_1,
      i_2, i_3, i_4, i_5, i_e] at h1A'
    unfold uW AW
    ring_nf at h1A' ⊢
    linarith
  have hP : W (insert 0 (insert 1 ∅)) * W ∅ ≤ W (insert 0 ∅) * W (insert 1 ∅) :=
    pairing_Wm G w hw h
  have hD : 0 < W ∅ := lt_of_lt_of_le one_pos (one_le_Wm_empty G w hw T hTinj)
  exact class_7675_abs W W' hW' (rayAll_Wm G w hw T) (rayAll_Wm G w hw (Tsw T)) hD
    (Wm_nonneg G w hw T) h1B h1A hP

/-- The sector decomposition of Theorem 1.2 of forest-correlations
(`joint_bound_of_sector_masses`) with a general constant `C ≥ 1` in place of `1 + ε`. -/
theorem joint_bound_const [Fintype E] (w : E → ℝ) {e f : E} (hw : ∀ g, 0 ≤ w g)
    {n A B U a b C : ℝ} (hC : 1 ≤ C)
    (hn : 0 < n) (hA : 0 < A) (hB : 0 < B) (hU : 1 ≤ U)
    (ha : 0 < a) (hb : 0 < b)
    (hnEq : mass G w (fun F => e ∉ F ∧ f ∉ F) = n)
    (hAEq : mass G w (fun F => e ∈ F ∧ f ∉ F) = A * a)
    (hBEq : mass G w (fun F => e ∉ F ∧ f ∈ F) = B * b)
    (hUEq : mass G w (fun F => e ∈ F ∧ f ∈ F) = U * a * b)
    (hloc : n * U / (A * B) ≤ C) :
    prob G w (fun F => e ∈ F ∧ f ∈ F) ≤
      C * prob G w (fun F => e ∈ F) * prob G w (fun F => f ∈ F) := by
  have hU₀ : 0 < U := lt_of_lt_of_le zero_lt_one hU
  let total := mass G w (fun _ : Finset E => True)
  have htotal : 0 < total := total_mass_pos G w hw
  obtain ⟨hZ, hPe, hPf⟩ := two_label_sector_masses G w e f
  rw [hnEq, hAEq, hBEq, hUEq] at hZ
  rw [hAEq, hUEq] at hPe
  rw [hBEq, hUEq] at hPf
  have hden : 0 < (A + U * b) * (B + U * a) := by positivity
  have hratio := (Edge.Scalar.transfer_ratio_le_max hn hA hB hU ha.le hb.le).trans
    (max_le hC hloc)
  have hmul := (div_le_iff₀ hden).mp hratio
  change U * (n + A * a + B * b + U * a * b) ≤ _ at hmul
  rw [← hZ] at hmul
  change U * total ≤ _ at hmul
  unfold prob
  rw [hUEq, hPe, hPf]
  change U * a * b / total ≤ C * ((A * a + U * a * b) / total) *
    ((B * b + U * a * b) / total)
  have hfac : 0 ≤ a * b / (total * total) := by positivity
  calc
    _ = (U * total) * (a * b / (total * total)) := by field_simp
    _ ≤ (C * ((A + U * b) * (B + U * a))) * (a * b / (total * total)) :=
      mul_le_mul_of_nonneg_right hmul hfac
    _ = _ := by field_simp

private theorem weight_update_nonneg' (w : E → ℝ) (hw : ∀ g, 0 ≤ w g)
    (e : E) {t : ℝ} (ht : 0 ≤ t) : ∀ g, 0 ≤ Function.update w e t g := by
  intro g
  by_cases hg : g = e
  · subst g
    simpa only [Function.update_self] using ht
  · simpa only [Function.update_of_ne hg] using hw g

/-- The disjoint-ends case. -/
theorem edge_bound_disjoint_7675 [Fintype V] [Fintype E] (w : E → ℝ) (hw : ∀ g, 0 ≤ w g)
    {e f : E} (h : [G.src e, G.dst e, G.src f, G.dst f].Nodup) (he : 0 < w e) (hf : 0 < w f) :
    prob G w (fun F => e ∈ F ∧ f ∈ F) ≤
      (76 / 75) * prob G w (fun F => e ∈ F) * prob G w (fun F => f ∈ F) := by
  have hef : e ≠ f := by
    intro hef
    subst f
    simp at h
  let ν := Function.update (Function.update w e 0) f 0
  have hν : ∀ g, 0 ≤ ν g :=
    weight_update_nonneg' _ (weight_update_nonneg' w hw e (le_refl 0)) f (le_refl 0)
  set T : Fin 4 → V := ![G.src e, G.dst e, G.src f, G.dst f] with hT
  set W := Wm G ν T with hW
  have hcl : nW W * uW W ≤ 76 / 75 * AW W * BW W := class_bound_Wm G ν hν e f h
  have hTinj : Injective T := by
    obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ :
        G.src e ≠ G.dst e ∧ G.src e ≠ G.src f ∧ G.src e ≠ G.dst f ∧ G.dst e ≠ G.src f ∧
          G.dst e ≠ G.dst f ∧ G.src f ≠ G.dst f := by
      simpa [and_assoc] using h
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [T, Ne.symm hab, Ne.symm hac, Ne.symm had, Ne.symm hbc, Ne.symm hbd, Ne.symm hcd]
  have hD : 1 ≤ W ∅ := one_le_Wm_empty G ν hν T hTinj
  have hnn := Wm_nonneg G ν hν T
  obtain ⟨hn₀, hA₀, hB₀, hU₀⟩ := disjoint_sector_masses G w hw hef
  have eN : nW W = mass G ν (fun _ => True) := nW_Wm G ν T
  have eA : AW W = mass G ν (fun F => ¬ Conn G F (G.src e) (G.dst e)) := AW_Wm G ν T
  have eB : BW W = mass G ν (fun F => ¬ Conn G F (G.src f) (G.dst f)) := BW_Wm G ν T
  have eU : uW W = mass G ν (fun F => ¬ Conn G F (G.src f) (G.dst f) ∧
      ¬ Conn G (insert f F) (G.src e) (G.dst e)) := by
    rw [uW_Wm]
    apply mass_congr
    intro F _
    rw [conn_insert_ends_iff]
    exact Iff.rfl
  have hA : 0 < AW W := by
    unfold AW
    linarith [hnn (insert 1 (insert 2 (insert 3 ∅))), hnn (insert 1 (insert 4 (insert 5 ∅))),
      hnn (insert 2 (insert 5 ∅)), hnn (insert 3 (insert 4 ∅)), hnn (insert 2 ∅),
      hnn (insert 3 ∅), hnn (insert 4 ∅), hnn (insert 5 ∅), hnn (insert 1 ∅)]
  have hB : 0 < BW W := by
    unfold BW
    linarith [hnn (insert 0 (insert 2 (insert 4 ∅))), hnn (insert 0 (insert 3 (insert 5 ∅))),
      hnn (insert 2 (insert 5 ∅)), hnn (insert 3 (insert 4 ∅)), hnn (insert 0 ∅),
      hnn (insert 2 ∅), hnn (insert 3 ∅), hnn (insert 4 ∅), hnn (insert 5 ∅)]
  have hU : 1 ≤ uW W := by
    unfold uW
    linarith [hnn (insert 2 ∅), hnn (insert 3 ∅), hnn (insert 4 ∅), hnn (insert 5 ∅)]
  have hn : 0 < nW W := by rw [eN]; exact total_mass_pos G ν hν
  have hloc : nW W * uW W / (AW W * BW W) ≤ 76 / 75 := by
    rw [div_le_iff₀ (mul_pos hA hB)]
    linarith
  apply joint_bound_const G w hw (by norm_num) hn hA hB hU he hf
  · rw [hn₀, eN]
  · rw [hA₀, eA]; ring
  · rw [hB₀, eB]; ring
  · rw [hU₀, eU]; ring
  · exact hloc

/-- **Main theorem.** For every finite loopless multigraph with nonnegative edge weights and any
two distinct edges `e, f`, `P(e, f ∈ F) ≤ (76/75) P(e ∈ F) P(f ∈ F)` for the weighted random
spanning forest `F`. -/
theorem edge_bound_7675 {V E} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ)
    (hw : ∀ e, 0 ≤ w e) (e f : E) (hef : e ≠ f) :
    prob G w (fun F => e ∈ F ∧ f ∈ F) ≤
      (76 / 75) * prob G w (fun F => e ∈ F) * prob G w (fun F => f ∈ F) := by
  have hC : (1 : ℝ) ≤ 76 / 75 := by norm_num
  by_cases he : w e = 0
  · exact edge_bound_degenerate G w hw hef (Or.inl he) (zero_le_one.trans hC)
  by_cases hf : w f = 0
  · exact edge_bound_degenerate G w hw hef (Or.inr (Or.inl hf)) (zero_le_one.trans hC)
  by_cases hdisjoint : [G.src e, G.dst e, G.src f, G.dst f].Nodup
  · exact edge_bound_disjoint_7675 G w hw hdisjoint
      (lt_of_le_of_ne (hw e) (Ne.symm he)) (lt_of_le_of_ne (hw f) (Ne.symm hf))
  · have hcommon : G.src e = G.src f ∨ G.src e = G.dst f ∨
        G.dst e = G.src f ∨ G.dst e = G.dst f := by
      by_contra! h
      obtain ⟨h₁, h₂, h₃, h₄⟩ := h
      exact hdisjoint (by simp [G.loopless e, G.loopless f, h₁, h₂, h₃, h₄])
    have hnegative : prob G w (fun F => e ∈ F ∧ f ∈ F) ≤
        prob G w (fun F => e ∈ F) * prob G w (fun F => f ∈ F) := by
      rcases hcommon with h | h | h | h
      · exact edge_negative_of_incident G hef (Or.inl rfl) (Or.inl h.symm) w hw
      · exact edge_negative_of_incident G hef (Or.inl rfl) (Or.inr h.symm) w hw
      · exact edge_negative_of_incident G hef (Or.inr rfl) (Or.inl h.symm) w hw
      · exact edge_negative_of_incident G hef (Or.inr rfl) (Or.inr h.symm) w hw
    apply hnegative.trans
    have hfirst := mul_le_mul_of_nonneg_right hC (prob_nonneg G w hw (fun F => e ∈ F))
    rw [one_mul] at hfirst
    exact mul_le_mul_of_nonneg_right hfirst (prob_nonneg G w hw _)

end Full

#print axioms Full.edge_bound_7675
