import CoverFour.ThreeSpecial.SortedTerms

/-!
# The kernel check of the polynomial identity for `E3`
-/

open Finset

namespace CoverFour.ThreeSpecial
open CoverFour.Certificate
set_option maxRecDepth 1000000

/-- All digits of the 15 places are below 16. -/
def gd15 (L : SP) : Bool := L.all fun t => Nat.beq (Nat.land t.1 (mk 15)) 0
lemma good15 {u : List ℝ} (hu : u.length = 15) {L : SP} (h : gd15 L = true) : Good u L := fun t ht =>
  Gd_of_land 15 u hu.le _ (Nat.eq_of_beq_eq_true (List.all_eq_true.1 h t ht))

/-- The ten parts of `E3det` with the factors `co (x 0) s0`. -/
def prts : List (ℕ × SP) := [(1, dec L0), (32, dec L1), (1024, dec L2), (32768, dec L3), (33, dec L4), (1025, dec L5), (32769, dec L6),
  (1056, dec L7), (32800, dec L8), (33792, dec L9)]
def detL : SP := sumL (prts.map fun q => shift q.1 1 q.2)
theorem ckG : (prts.all fun q => gd15 q.2 && Nat.beq (Nat.land q.1 (mk 15)) 0) = true := by decide +kernel
theorem ckE3 : (Nat.blt (deg MxE) 16 && Nat.blt (deg CxE) 16 && Nat.blt (deg chE) 16 && vb 15 MxE && vb 15 CxE && vb 15 chE &&
    zeroB (addP (addP detL (addP (nf MxE) (nf CxE))) (smul (-1) (nf chE)))) = true := by decide +kernel

lemma ev_detL' (u : List ℝ) (hu : u.length = 15) : ev u detL = (prts.map fun q => mev u q.1 * ev u q.2).sum := by
  rw [detL, ev_sumL, List.map_map]
  congr 1
  refine List.map_congr_left fun q hq => ?_
  have := List.all_eq_true.1 ckG q hq
  simp only [Bool.and_eq_true] at this
  rw [Function.comp, ev_shift _ _ _ (Gd_of_land 15 _ hu.le _ (Nat.eq_of_beq_eq_true this.2)) _ (good15 hu this.1)]
  push_cast; ring
section
variable (x : Fin 3 → Fin 4 → ℝ) (y : Fin 3 → ℝ)
lemma v0 : mev (vals x y) 1 = x 0 0 := by simp [mev, vals]
lemma v1 : mev (vals x y) 32 = x 0 1 := by simp [mev, vals]
lemma v2 : mev (vals x y) 1024 = x 0 2 := by simp [mev, vals]
lemma v3 : mev (vals x y) 32768 = x 0 3 := by simp [mev, vals]
lemma v4 : mev (vals x y) 33 = x 0 0 * x 0 1 := by simp [mev, vals]
lemma v5 : mev (vals x y) 1025 = x 0 0 * x 0 2 := by simp [mev, vals]
lemma v6 : mev (vals x y) 32769 = x 0 0 * x 0 3 := by simp [mev, vals]
lemma v7 : mev (vals x y) 1056 = x 0 1 * x 0 2 := by simp [mev, vals]
lemma v8 : mev (vals x y) 32800 = x 0 1 * x 0 3 := by simp [mev, vals]
lemma v9 : mev (vals x y) 33792 = x 0 2 * x 0 3 := by simp [mev, vals]
lemma sum_co (x : Fin 4 → ℝ) (f : Ix → ℝ) : ∑ s : Ix, co x s * f s =
    x 0 * f (.inl 0) + (x 1 * f (.inl 1) + (x 2 * f (.inl 2) + (x 3 * f (.inl 3) + (x 0 * x 1 * f (.inr (0, 1)) + (x 0 * x 2 * f (.inr (0, 2))
      + (x 0 * x 3 * f (.inr (0, 3)) + (x 1 * x 2 * f (.inr (1, 2)) + (x 1 * x 3 * f (.inr (1, 3)) + (x 2 * x 3 * f (.inr (2, 3)) + 0))))))))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_four, co]
  simp [Fin.lt_def]
  ring
lemma ev_detL : ev (vals x y) detL = E3det x y := by
  rw [ev_detL' _ rfl, den_detP, sum_co]
  simp only [prts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]
  rw [← isL_den ck0 _ rfl, ← isL_den ck1 _ rfl, ← isL_den ck2 _ rfl, ← isL_den ck3 _ rfl, ← isL_den ck4 _ rfl, ← isL_den ck5 _ rfl,
    ← isL_den ck6 _ rfl, ← isL_den ck7 _ rfl, ← isL_den ck8 _ rfl, ← isL_den ck9 _ rfl]
end

/-- `E3` is the chain of the tables. -/
theorem E3_chain (y : Fin 3 → ℝ) (u v w : Fin 5 → ℝ) : E3 ![w4 u, w4 v, w4 w] y =
    Automaton.sum1 u [Automaton.k30] 0 fun t => Automaton.sum1 v k3sp t fun t' => Automaton.sum1 w k3sp t' (g3 y) := by
  have h := ckE3
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  have := ev_zero (vals ![w4 u, w4 v, w4 w] y) _ h7
  rw [ev_addP, ev_smul, ev_addP, ev_addP, ev_detL, (nf_spec _ 15 rfl _ h1 h4).1, (nf_spec _ 15 rfl _ h2 h5).1,
    (nf_spec _ 15 rfl _ h3 h6).1, den_MxE, den_CxE, den_chE] at this
  rw [E3, E3match_eq, E3cube_eq]
  push_cast at this; linarith

end CoverFour.ThreeSpecial
