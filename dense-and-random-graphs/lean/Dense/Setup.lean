import Dense.Gapineq

/-!
# The bounds on the coefficients, in the form of `Ctx.cb`
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Matrix

namespace Dense
universe u

theorem cb_bound (M P B : ℝ) (hM : 0 ≤ M) (hP : 0 ≤ P) (hB : 1 ≤ B) : ∃ A0 : ℝ, 0 ≤ A0 ∧ ∃ N : ℝ, ∀ {V : Type u} [DecidableEq V] [Fintype V]
    (L : List (Ed V)) (p : V → ℝ), 1 ≤ Fintype.card V → (∀ i j, |wL L i j| ≤ M) → N ≤ Fintype.card V → (∀ i, |p i| ≤ P * nu V) →
      ∀ r ≤ 4, ∀ S S' : Finset V, S'.card ≤ S.card + 2 → S.card ≤ S'.card + 1 →
        |co r p L S'| * (((S.card : ℝ) + 2) ^ 4 * (B * nu V) ^ S.card) ≤ A0 * om S := by
  set θ : ℝ := 1 / (256 * B) with hθd
  have hB0 : 0 < B := by linarith
  have hθ : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by rw [hθd, div_le_one (by positivity)]; linarith
  choose Ar hAr hco using fun r : ℕ => co_bound.{u} r M P θ hM hP hθ hθ1
  refine ⟨∑ r ∈ range 5, 64 * Ar r / θ, Finset.sum_nonneg fun r _ => by have := hAr r; positivity, 4 * P / θ, ?_⟩
  intro V _ _ L p hn hw hN hp r hr S S' h1 h2
  have hn0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have hν : 0 < nu V := by unfold nu; positivity
  have e1 := hco r L p (Fintype.card V) hw hN hn0 (fun i => by simpa [nu, div_eq_mul_inv] using hp i) S'
  have hA := hAr r
  have e2 : 64 * Ar r / θ ≤ ∑ r ∈ range 5, 64 * Ar r / θ :=
    Finset.single_le_sum (f := fun r => 64 * Ar r / θ) (fun r _ => by have := hAr r; positivity) (Finset.mem_range.2 (by omega))
  set s := S.card
  have f1 : (S'.card.factorial : ℝ) ≤ ((s : ℝ) + 2) ^ 2 * s.factorial := by
    have := Nat.factorial_le h1
    have e : ((s + 2).factorial : ℝ) = ((s : ℝ) + 2) * (((s : ℝ) + 1) * s.factorial) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    calc (S'.card.factorial : ℝ) ≤ ((s + 2).factorial : ℝ) := by exact_mod_cast this
      _ = ((s : ℝ) + 2) * (((s : ℝ) + 1) * s.factorial) := e
      _ ≤ ((s : ℝ) + 2) * (((s : ℝ) + 2) * s.factorial) := by gcongr; norm_num
      _ = _ := by ring
  have f2 : θ ^ S'.card ≤ θ ^ s / θ := by
    rw [le_div_iff₀ hθ, ← pow_succ]
    exact pow_le_pow_of_le_one hθ.le hθ1 h2
  have f3 : ((s : ℝ) + 2) ^ 6 ≤ 64 * 64 ^ s := by
    have h3 : ((s : ℝ) + 2) ≤ 2 ^ (s + 1) := by
      have : s + 2 ≤ 2 ^ (s + 1) := Nat.lt_two_pow_self
      exact_mod_cast this
    calc ((s : ℝ) + 2) ^ 6 ≤ (2 ^ (s + 1)) ^ 6 := by gcongr
      _ = (2 ^ 6) ^ (s + 1) := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ = _ := by norm_num [pow_succ]; ring
  have f4 : (64 : ℝ) ^ s * θ ^ s * (B * nu V) ^ s = (nu V / 4) ^ s := by
    rw [← mul_pow, ← mul_pow]; congr 1; rw [hθd]; field_simp; norm_num
  calc |co r p L S'| * (((s : ℝ) + 2) ^ 4 * (B * nu V) ^ s)
      ≤ (Ar r * (θ ^ s / θ) * (((s : ℝ) + 2) ^ 2 * s.factorial)) * (((s : ℝ) + 2) ^ 4 * (B * nu V) ^ s) := by
        refine mul_le_mul_of_nonneg_right (e1.trans ?_) (by positivity)
        gcongr
    _ = Ar r / θ * (((s : ℝ) + 2) ^ 6) * (θ ^ s * (B * nu V) ^ s * s.factorial) := by ring
    _ ≤ Ar r / θ * (64 * 64 ^ s) * (θ ^ s * (B * nu V) ^ s * s.factorial) := by gcongr
    _ = 64 * Ar r / θ * (s.factorial * (64 ^ s * θ ^ s * (B * nu V) ^ s)) := by ring
    _ = 64 * Ar r / θ * om S := by rw [f4]; rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right e2 (om_nonneg S)

end Dense
