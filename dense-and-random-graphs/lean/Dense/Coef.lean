import Dense.Count

/-!
# The coefficients `co r` and the basic sum over sets
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Matrix

namespace Dense
universe u
section
variable {V : Type u} [DecidableEq V]

/-- `r (r+1) ⋯ (r+k-1)`: the coefficients of `(1-x)^{-r}` times `k!`. -/
noncomputable def ask (r k : ℕ) : ℝ := (r.ascFactorial k : ℝ)

theorem ask_two : ask 2 = rf := by
  funext k
  have h : Nat.ascFactorial 2 k = (k + 1).factorial := by
    have := Nat.factorial_mul_ascFactorial 1 k
    simpa [add_comm] using this
  simp only [ask, rf, h]

theorem ask_succ (r k : ℕ) : ask r (k + 1) = r * ask (r + 1) k := by
  have := Nat.succ_ascFactorial r k
  simp only [ask, Nat.ascFactorial_succ]
  rw [← this]; push_cast; rfl

noncomputable def co (r : ℕ) (p : V → ℝ) (L : List (Ed V)) (S : Finset V) : ℝ := cf (ask r) p L S

/-- Exposure of one vertex. -/
theorem co_insert (r : ℕ) (p : V → ℝ) (L : List (Ed V)) {i : V} {S : Finset V} (hi : i ∉ S) :
    co r p L (insert i S) = co r p L S + r * p i * co (r + 1) p L S - ∑ j ∈ S, wL L i j * co r p L (S.erase j) := by
  rw [co, cf_insert _ _ _ hi]
  have h1 : ∑ A ∈ S.powerset, ask r (A.card + 1) * (∏ i ∈ A, p i) * mt L (S \ A) = r * co (r + 1) p L S := by
    rw [co, cf, Finset.mul_sum]
    exact Finset.sum_congr rfl fun A _ => by rw [ask_succ]; ring
  have h2 : ∑ A ∈ S.powerset, ask r A.card * (∏ i ∈ A, p i) * mt L (insert i (S \ A)) =
      co r p L S - ∑ j ∈ S, wL L i j * co r p L (S.erase j) := by
    have h3 : ∑ j ∈ S, wL L i j * co r p L (S.erase j) = ∑ j ∈ S, ∑ A ∈ (S.erase j).powerset,
        wL L i j * (ask r A.card * (∏ i ∈ A, p i) * mt L ((S \ A).erase j)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [co, cf, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro A _
      rw [Finset.erase_sdiff_comm]
    rw [h3, sum_erase_powerset S fun A j => wL L i j * (ask r A.card * (∏ i ∈ A, p i) * mt L ((S \ A).erase j)), co, cf,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro A _
    rw [mt_insert L (fun h => hi (mem_sdiff.1 h).1), mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2]; ring

theorem ask_le (r k : ℕ) : ask r k ≤ 2 ^ (r + k) * k.factorial := by
  have h1 : r.ascFactorial k = k.factorial * (r + k - 1).choose k := Nat.ascFactorial_eq_factorial_mul_choose' r k
  have h2 : (r + k - 1).choose k ≤ 2 ^ (r + k) := (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [ask, h1]
  push_cast
  rw [mul_comm]
  gcongr
  exact_mod_cast h2

theorem ask_nonneg (r k : ℕ) : 0 ≤ ask r k := Nat.cast_nonneg _

theorem geom_two (n : ℕ) : ∑ k ∈ range n, ((1 : ℝ) / 2) ^ k ≤ 2 := sum_geometric_two_le n

theorem co_bound (r : ℕ) (M P θ : ℝ) (hM : 0 ≤ M) (hP : 0 ≤ P) (hθ : 0 < θ) (hθ1 : θ ≤ 1) : ∃ A : ℝ, 0 < A ∧
    ∀ {V : Type u} [DecidableEq V] (L : List (Ed V)) (p : V → ℝ) (n : ℝ), (∀ i j, |wL L i j| ≤ M) → 4 * P / θ ≤ n → 0 < n →
      (∀ i, |p i| ≤ P / n) → ∀ S : Finset V, |co r p L S| ≤ A * θ ^ S.card * S.card.factorial := by
  obtain ⟨A, hA, hmt⟩ := mt_bound.{u} M θ hM hθ hθ1
  refine ⟨A * 2 ^ r * 2, by positivity, ?_⟩
  intro V _ L p n hw hn hn0 hp S
  have hq : 0 ≤ P / n := by positivity
  have h1 : |co r p L S| ≤ ∑ B ∈ S.powerset, ask r B.card * (P / n) ^ B.card * (A * θ ^ (S.card - B.card) * ((S.card - B.card).factorial : ℝ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun B hB => ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (ask_nonneg _ _), Finset.abs_prod]
    have a1 : ∏ i ∈ B, |p i| ≤ (P / n) ^ B.card :=
      (Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => hp i).trans_eq (by rw [Finset.prod_const])
    have a2 := hmt L hw (S \ B)
    rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.1 hB)] at a2
    have a3 := ask_nonneg r B.card
    have a4 : 0 ≤ ∏ i ∈ B, |p i| := Finset.prod_nonneg fun i _ => abs_nonneg _
    gcongr
  refine h1.trans ?_
  rw [Finset.sum_powerset_apply_card (fun k => ask r k * (P / n) ^ k * (A * θ ^ (S.card - k) * ((S.card - k).factorial : ℝ)))]
  have h2 : ∀ k ∈ range (S.card + 1), S.card.choose k • (ask r k * (P / n) ^ k * (A * θ ^ (S.card - k) * ((S.card - k).factorial : ℝ))) ≤
      A * 2 ^ r * θ ^ S.card * S.card.factorial * (1 / 2) ^ k := by
    intro k hk
    have hk' : k ≤ S.card := by simpa [Nat.lt_succ_iff] using hk
    have b1 : (S.card.choose k : ℝ) * k.factorial * (S.card - k).factorial = S.card.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk'
    have b2 : θ ^ S.card = θ ^ k * θ ^ (S.card - k) := by rw [← pow_add]; congr 1; omega
    have b3 : 2 * (P / n) ≤ θ * (1 / 2) := by
      rw [div_le_iff₀ hθ] at hn
      rw [← mul_div_assoc, div_le_iff₀ hn0]; linarith
    have b4 : (2 * (P / n)) ^ k ≤ (θ * (1 / 2)) ^ k := pow_le_pow_left₀ (by positivity) b3 k
    rw [nsmul_eq_mul]
    calc (S.card.choose k : ℝ) * (ask r k * (P / n) ^ k * (A * θ ^ (S.card - k) * ((S.card - k).factorial : ℝ)))
        ≤ (S.card.choose k : ℝ) * (2 ^ (r + k) * k.factorial * (P / n) ^ k * (A * θ ^ (S.card - k) * ((S.card - k).factorial : ℝ))) := by
          have := ask_le r k
          gcongr
      _ = A * 2 ^ r * θ ^ (S.card - k) * ((S.card.choose k : ℝ) * k.factorial * (S.card - k).factorial) * (2 * (P / n)) ^ k := by
          rw [pow_add, mul_pow]; ring
      _ ≤ A * 2 ^ r * θ ^ (S.card - k) * ((S.card.choose k : ℝ) * k.factorial * (S.card - k).factorial) * (θ * (1 / 2)) ^ k := by
          gcongr
      _ = _ := by rw [b1, b2, mul_pow]; ring
  refine (Finset.sum_le_sum h2).trans ?_
  rw [← Finset.mul_sum]
  have h3 := geom_two (S.card + 1)
  calc _ ≤ A * 2 ^ r * θ ^ S.card * S.card.factorial * 2 := by gcongr
    _ = _ := by ring

variable [Fintype V]

/-- **The basic sum.** Every prescribed point costs a factor `1/n`. -/
theorem set_sum (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1 / 4) (T : Finset V) (hn : 0 < Fintype.card V) :
    ∑ S : Finset V, (if T ⊆ S then (S.card.factorial : ℝ) * (t / Fintype.card V) ^ S.card else 0) ≤
      2 * T.card.factorial * (2 * t / Fintype.card V) ^ T.card := by
  set n : ℝ := (Fintype.card V : ℝ) with hnn
  have hn0 : 0 < n := by rw [hnn]; exact_mod_cast hn
  set q := T.card with hq
  have h1 : ∑ S : Finset V, (if T ⊆ S then (S.card.factorial : ℝ) * (t / n) ^ S.card else 0) =
      ∑ S ∈ Tᶜ.powerset, ((S.card + q).factorial : ℝ) * (t / n) ^ (S.card + q) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun S => S \ T) (fun S => S ∪ T) ?_ ?_ ?_ ?_ ?_
    · intro S _
      rw [Finset.mem_powerset]; intro x hx
      simp only [mem_sdiff] at hx; simp [hx.2]
    · intro S _; simp
    · intro S hS
      simp only [mem_filter] at hS
      exact Finset.sdiff_union_of_subset hS.2
    · intro S hS
      rw [Finset.mem_powerset] at hS
      apply Finset.union_sdiff_cancel_right
      rw [Finset.disjoint_left]; intro x hx hx'
      have := hS hx; simp at this; exact this hx'
    · intro S hS
      simp only [mem_filter] at hS
      rw [Finset.card_sdiff_add_card_eq_card hS.2]
  rw [h1, Finset.sum_powerset_apply_card (fun k => ((k + q).factorial : ℝ) * (t / n) ^ (k + q))]
  have h2 : ∀ k ∈ range (Tᶜ.card + 1), Tᶜ.card.choose k • (((k + q).factorial : ℝ) * (t / n) ^ (k + q)) ≤
      q.factorial * (2 * t / n) ^ q * (1 / 2) ^ k := by
    intro k _
    rw [nsmul_eq_mul]
    have a1 : (Tᶜ.card.choose k : ℝ) ≤ n ^ k / k.factorial := by
      refine (Nat.choose_le_pow_div k _).trans ?_
      have : ((Tᶜ.card : ℕ) : ℝ) ≤ n := by rw [hnn]; exact_mod_cast Finset.card_le_univ _
      gcongr
    have a2 : ((k + q).factorial : ℝ) ≤ 2 ^ (k + q) * (k.factorial * q.factorial) := by
      have := Nat.add_choose_mul_factorial_mul_factorial k q
      have h3 : (k + q).choose q ≤ 2 ^ (k + q) := Nat.choose_le_two_pow _ _
      have h4 : ((k + q).factorial : ℝ) = ((k + q).choose q : ℝ) * k.factorial * q.factorial := by exact_mod_cast this.symm
      rw [h4, mul_assoc]
      gcongr
      exact_mod_cast h3
    calc (Tᶜ.card.choose k : ℝ) * (((k + q).factorial : ℝ) * (t / n) ^ (k + q))
        ≤ n ^ k / k.factorial * (2 ^ (k + q) * (k.factorial * q.factorial) * (t / n) ^ (k + q)) := by gcongr
      _ = q.factorial * (2 * t / n) ^ q * (2 * t) ^ k := by
          rw [pow_add, pow_add, div_pow, div_pow, div_pow, mul_pow, mul_pow]
          have : (k.factorial : ℝ) ≠ 0 := by positivity
          field_simp
      _ ≤ q.factorial * (2 * t / n) ^ q * (1 / 2) ^ k := by
          have : 2 * t ≤ 1 / 2 := by linarith
          gcongr
  refine (Finset.sum_le_sum h2).trans ?_
  rw [← Finset.mul_sum]
  have h3 := geom_two (Tᶜ.card + 1)
  calc _ ≤ q.factorial * (2 * t / n) ^ q * 2 := by gcongr
    _ = _ := by ring

end

/-! ## Permutations with prescribed values -/

section
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- The product over the rows is at most the product of the row sums; the rows in `R` have a prescribed column. -/
theorem perm_sum_le (M : Matrix ι ι ℝ) (R : Finset ι) (φ : ι → ι) (b : ι → ℝ) (hb : ∀ i ∉ R, ∑ j, |M i j| ≤ b i) :
    ∑ σ : Equiv.Perm ι, (if ∀ i ∈ R, σ i = φ i then ∏ i, |M i (σ i)| else 0) ≤ (∏ i ∈ R, |M i (φ i)|) * ∏ i ∈ Rᶜ, b i := by
  let t : ι → Finset ι := fun i => if i ∈ R then {φ i} else univ
  have h1 : ∑ σ : Equiv.Perm ι, (if ∀ i ∈ R, σ i = φ i then ∏ i, |M i (σ i)| else 0) ≤ ∑ f ∈ Fintype.piFinset t, ∏ i, |M i (f i)| := by
    rw [← Finset.sum_filter]
    have h2 : ∑ σ ∈ univ.filter (fun σ : Equiv.Perm ι => ∀ i ∈ R, σ i = φ i), ∏ i, |M i (σ i)| =
        ∑ f ∈ (univ.filter (fun σ : Equiv.Perm ι => ∀ i ∈ R, σ i = φ i)).map ⟨fun σ : Equiv.Perm ι => (σ : ι → ι), DFunLike.coe_injective⟩,
          ∏ i, |M i (f i)| := by rw [Finset.sum_map]; rfl
    rw [h2]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro f hf
      simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk] at hf
      obtain ⟨σ, hσ, rfl⟩ := hf
      rw [Fintype.mem_piFinset]
      intro i
      by_cases hi : i ∈ R <;> simp [t, hi, hσ]
    · intro f _ _
      exact Finset.prod_nonneg fun i _ => abs_nonneg _
  refine h1.trans ?_
  refine (le_of_eq (Finset.prod_univ_sum t (fun i j => |M i j|)).symm).trans ?_
  rw [← Finset.prod_mul_prod_compl R]
  apply le_of_eq_of_le (b := (∏ i ∈ R, |M i (φ i)|) * ∏ i ∈ Rᶜ, ∑ j, |M i j|)
  · congr 1
    · exact Finset.prod_congr rfl fun i hi => by simp [t, hi]
    · exact Finset.prod_congr rfl fun i hi => by simp [t, Finset.mem_compl.1 hi]
  · apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun i _ => abs_nonneg _)
    exact Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) fun i hi => hb i (Finset.mem_compl.1 hi)

end
end Dense
