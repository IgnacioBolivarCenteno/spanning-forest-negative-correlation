import Dense.Setup

/-!
# The gauge, and the standing bounds on a dense graph
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Matrix

namespace Dense
universe u

noncomputable def DP (δ M P : ℝ) : ℝ := 2 * P * (P + M / δ) / δ + P / δ

section
variable {V : Type u} [DecidableEq V] [Fintype V] {L : List (Ed V)} {δ M : ℝ}

/-- The entries of the inverse, in powers of `ν = 1/n`. -/
theorem green {p : V → ℝ} {P : ℝ} (hP0 : 0 ≤ P) (hn : 1 ≤ Fintype.card V) (hδ : 0 < δ) (hM : 1 ≤ M) (hp : ∑ i, p i = 1) (hw : ∀ i j, 0 ≤ wL L i j)
    (hov : Osc (wL L) (δ * Fintype.card V)) (hdiag : ∀ i, wL L i i = 0) (hwM : ∀ i j, wL L i j ≤ M)
    (hP : ∀ i, |p i| ≤ P * nu V) {h : Matrix (Option V) (Option V) ℝ} (hh : LL p L * h = 1) :
    (∀ i j, i ≠ j → |h (some i) (some j)| ≤ DP δ M P * nu V ^ 2) ∧
    (∀ i, nu V / M - DP δ M P * nu V ^ 2 ≤ h (some i) (some i) ∧ h (some i) (some i) ≤ nu V / δ + DP δ M P * nu V ^ 2) ∧
    (∀ j, h none (some j) = 1) := by
  have hn0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have hν : 0 < nu V := by unfold nu; positivity
  have hnν : (Fintype.card V : ℝ) * nu V = 1 := by unfold nu; exact mul_inv_cancel₀ hn0.ne'
  have hc : 0 < δ * (Fintype.card V : ℝ) := by positivity
  have hinv : (δ * (Fintype.card V : ℝ))⁻¹ = nu V / δ := by unfold nu; rw [mul_inv]; ring
  have key := fun i j => green_bound hp hw hc hov hdiag hwM hP hh i j
  have hsz : (Fintype.card V * (P * nu V)) * (2 * (P * nu V + M / (δ * Fintype.card V)) / (δ * Fintype.card V)) + P * nu V / (δ * Fintype.card V) =
      DP δ M P * nu V ^ 2 := by
    rw [show (Fintype.card V : ℝ) * (P * nu V) = P * ((Fintype.card V : ℝ) * nu V) by ring, hnν, div_eq_mul_inv, div_eq_mul_inv M, div_eq_mul_inv (P * nu V), hinv]
    unfold DP; field_simp
  rw [hsz] at key
  refine ⟨fun i j hij => ?_, fun i => ?_, fun j => (key j j).2⟩
  · have := (key i j).1; rwa [if_neg hij, sub_zero] at this
  · have h1 := (key i i).1
    rw [if_pos rfl] at h1
    set d := ∑ k, wL L i k
    have d1 : δ * Fintype.card V ≤ d := hov.2 i
    have d2 : d ≤ Fintype.card V * M := by
      have := Finset.sum_le_card_nsmul univ (fun k => wL L i k) M fun k _ => hwM i k
      rwa [nsmul_eq_mul, Finset.card_univ] at this
    have d0 : 0 < d := hc.trans_le d1
    have i1 : d⁻¹ ≤ nu V / δ := by rw [← hinv]; exact inv_anti₀ hc d1
    have i2 : nu V / M ≤ d⁻¹ := by
      have : nu V / M = ((Fintype.card V : ℝ) * M)⁻¹ := by unfold nu; rw [mul_inv]; ring
      rw [this]; exact inv_anti₀ d0 d2
    rw [abs_le] at h1
    constructor <;> linarith [h1.1, h1.2]

/-- A change of the gauge shifts the potentials by constants. -/
theorem gauge_col {p p0 : V → ℝ} (hp : ∑ i, p i = 1) {h h0 : Matrix (Option V) (Option V) ℝ} (hh : h * LL p L = 1) (hh0 : LL p0 L * h0 = 1)
    (hnone : ∀ j, h0 none (some j) = 1) {a b c : V}
    (hc : ∑ j, p j * (h0 (some j) (some a) - h0 (some j) (some b)) = h0 (some c) (some a) - h0 (some c) (some b)) :
    h (some c) (some a) = h (some c) (some b) := by
  have col : ∀ x i, lap (wL L) (fun j => h0 (some j) (some x)) i + p0 i = if i = x then 1 else 0 := by
    intro x i
    have h1 := (LL_mulVec p0 L (fun o => h0 o (some x))).1 i
    have h2 : (LL p0 L *ᵥ fun o => h0 o (some x)) (some i) = (LL p0 L * h0) (some i) (some x) := rfl
    rw [h2, hh0, hnone, mul_one] at h1
    rw [← h1, Matrix.one_apply]; simp
  let v : Option V → ℝ := fun o => o.elim 0 fun j => (h0 (some j) (some a) - h0 (some j) (some b)) - (h0 (some c) (some a) - h0 (some c) (some b))
  have hv : LL p L *ᵥ v = Pi.single (some a) 1 - Pi.single (some b) 1 := by
    obtain ⟨h1, h2⟩ := LL_mulVec p L v
    funext o
    rcases o with _ | i
    · rw [h2]
      simp only [v, Option.elim, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp] at hc ⊢
      simp only [Pi.sub_apply, Pi.single_apply]
      simp
      linarith
    · rw [h1]
      have e : lap (wL L) (fun j => v (some j)) i = lap (wL L) (fun j => h0 (some j) (some a)) i - lap (wL L) (fun j => h0 (some j) (some b)) i := by
        simp only [lap, v, Option.elim, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e]
      have c1 := col a i; have c2 := col b i
      simp only [Pi.sub_apply, Pi.single_apply, Option.some.injEq, v, Option.elim, mul_zero, add_zero]
      linarith
  have h3 : v = h *ᵥ (Pi.single (some a) 1 - Pi.single (some b) 1) := by rw [← hv, Matrix.mulVec_mulVec, hh, Matrix.one_mulVec]
  have h4 := congrFun h3 (some c)
  simp only [v, Option.elim, sub_self, Matrix.mulVec_sub, Matrix.mulVec_single_one, Pi.sub_apply, Matrix.col_apply] at h4
  linarith

theorem Gh_symm {h : Matrix (Option V) (Option V) ℝ} (hs : hᵀ = h) (a b c d : V) (x y : V ⊕ Fin 2) : Gh h a b c d x y = Gh h a b c d y x := by
  have h1 : ((mB a b c d)ᵀ * h * mB a b c d)ᵀ = (mB a b c d)ᵀ * h * mB a b c d := by
    rw [transpose_mul, transpose_mul, transpose_transpose, hs, Matrix.mul_assoc]
  have h2 : ∀ i j, h i j = h j i := fun i j => (congrFun (congrFun hs j) i)
  rcases x with x | x <;> rcases y with y | y
  · exact h2 _ _
  · rfl
  · rfl
  · exact congrFun (congrFun h1 y) x

/-- All hypotheses of `gap_nonneg` from the entries of the inverse. -/
theorem sizes {h : Matrix (Option V) (Option V) ℝ} (hs : hᵀ = h) (hn : 1 ≤ Fintype.card V) (hδ : 0 < δ) (hM : 1 ≤ M) {E : ℝ} (hE : 0 ≤ E)
    (h1 : ∀ i j, i ≠ j → |h (some i) (some j)| ≤ E * nu V ^ 2)
    (h2 : ∀ i, nu V / M - E * nu V ^ 2 ≤ h (some i) (some i) ∧ h (some i) (some i) ≤ nu V / δ + E * nu V ^ 2)
    (hsm : 4 * E * M * nu V ≤ 1) {a b c d : V} (hab : a ≠ b) (hcd : c ≠ d) (hac : h (some c) (some a) = h (some c) (some b))
    (hca : h (some a) (some c) = h (some a) (some d)) :
    (∀ i (U : Finset (V ⊕ Fin 2)), ∑ j ∈ U, |Gh h a b c d i j| ≤ (12 * (1 / δ + E) + 1) * nu V) ∧
    (∀ i, 1 / (2 * M) * nu V ≤ Gh h a b c d (.inl i) (.inl i)) ∧
    (∀ k ∉ ({a, b} : Finset V), |Gh h a b c d (.inr 0) (.inl k)| ≤ 2 * E * nu V ^ 2) ∧
    (∀ k ∉ ({c, d} : Finset V), |Gh h a b c d (.inr 1) (.inl k)| ≤ 2 * E * nu V ^ 2) ∧
    (∀ k ∈ ({c, d} : Finset V), Gh h a b c d (.inr 0) (.inl k) ^ 2 ≤ Gh h a b c d (.inr 0) (.inr 1) ^ 2) ∧
    (∀ k ∈ ({a, b} : Finset V), Gh h a b c d (.inr 1) (.inl k) ^ 2 ≤ Gh h a b c d (.inr 0) (.inr 1) ^ 2) ∧
    (∀ j ∈ ({a, b} : Finset V), (1 / (2 * M) * nu V) ^ 2 ≤ Gh h a b c d (.inr 0) (.inl j) ^ 2) ∧
    (∀ k ∈ ({c, d} : Finset V), (1 / (2 * M) * nu V) ^ 2 ≤ Gh h a b c d (.inr 1) (.inl k) ^ 2) := by
  have hn0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have hν : 0 < nu V := by unfold nu; positivity
  have hnν : (Fintype.card V : ℝ) * nu V = 1 := by unfold nu; exact mul_inv_cancel₀ hn0.ne'
  have hν1 : nu V ≤ 1 := by unfold nu; exact inv_le_one_of_one_le₀ (by exact_mod_cast hn)
  have sym := Gh_symm hs a b c d
  have vv : ∀ i j, Gh h a b c d (.inl i) (.inl j) = h (some i) (some j) := fun _ _ => rfl
  have r0 : ∀ j, Gh h a b c d (.inr 0) (.inl j) = h (some a) (some j) - h (some b) (some j) := fun j => (Gh_row h hs a b c d (.inl j)).1
  have r1 : ∀ j, Gh h a b c d (.inr 1) (.inl j) = h (some c) (some j) - h (some d) (some j) := fun j => (Gh_row h hs a b c d (.inl j)).2
  have hsy : ∀ i j, h i j = h j i := fun i j => (congrFun (congrFun hs j) i)
  set ν := nu V
  have hEν : E * ν ^ 2 ≤ 1 / (4 * M) * ν := by
    have : E * ν ≤ 1 / (4 * M) := by rw [le_div_iff₀ (by positivity)]; linarith
    calc E * ν ^ 2 = (E * ν) * ν := by ring
      _ ≤ _ := by gcongr
  have hm : ν / M = 4 * (1 / (4 * M) * ν) := by field_simp
  have hm2 : 1 / (2 * M) * ν = 2 * (1 / (4 * M) * ν) := by field_simp; norm_num
  have m0 : 0 < 1 / (4 * M) * ν := by positivity
  -- one entry
  set e0 := 1 / δ + E with he0
  have e00 : 0 ≤ e0 := by positivity
  have ent : ∀ i j, |h (some i) (some j)| ≤ e0 * ν := by
    intro i j
    have hE2 : E * ν ^ 2 ≤ E * ν := by have : ν ^ 2 ≤ ν := by nlinarith
                                       gcongr
    have hd : ν / δ = 1 / δ * ν := by ring
    have hd0 : 0 ≤ 1 / δ * ν := by positivity
    by_cases hij : i = j
    · subst hij
      rw [abs_le]; have := h2 i; rw [he0]
      have : 0 ≤ E * ν := by positivity
      constructor <;> linarith [(h2 i).1, (h2 i).2]
    · refine (h1 i j hij).trans ?_; rw [he0]; linarith
  have rowV : ∀ i, ∑ j, |h (some i) (some j)| ≤ 2 * e0 * ν := by
    intro i
    rw [← Finset.add_sum_erase univ _ (mem_univ i)]
    have : ∑ j ∈ univ.erase i, |h (some i) (some j)| ≤ E * ν := by
      refine (Finset.sum_le_card_nsmul _ _ (E * ν ^ 2) fun j hj => h1 i j (Finset.ne_of_mem_erase hj).symm).trans ?_
      rw [nsmul_eq_mul]
      have : (((univ : Finset V).erase i).card : ℝ) ≤ Fintype.card V := by exact_mod_cast Finset.card_le_univ _
      calc _ ≤ (Fintype.card V : ℝ) * (E * ν ^ 2) := by gcongr
        _ = ((Fintype.card V : ℝ) * ν) * (E * ν) := by ring
        _ = _ := by rw [hnν, one_mul]
    have h3 := ent i i
    have : E * ν ≤ e0 * ν := by rw [he0]; have : 0 ≤ 1 / δ := by positivity
                                gcongr; linarith
    linarith
  have mark : ∀ (ρ : Fin 2) (x : V ⊕ Fin 2) (m : ℝ), (∀ i : V, |Gh h a b c d (.inl i) x| ≤ m) → |Gh h a b c d (.inr ρ) x| ≤ 2 * m := by
    intro ρ x m hx
    have hr := Gh_row h hs a b c d x
    fin_cases ρ
    · change |Gh h a b c d (.inr 0) x| ≤ _
      rw [hr.1]; have := hx a; have := hx b; exact (abs_sub _ _).trans (by linarith)
    · change |Gh h a b c d (.inr 1) x| ≤ _
      rw [hr.2]; have := hx c; have := hx d; exact (abs_sub _ _).trans (by linarith)
  have mV : ∀ (ρ : Fin 2) (i : V), |Gh h a b c d (.inr ρ) (.inl i)| ≤ 2 * (e0 * ν) := fun ρ i => mark ρ _ _ fun j => ent j i
  have mV' : ∀ (ρ : Fin 2) (i : V), |Gh h a b c d (.inl i) (.inr ρ)| ≤ 2 * (e0 * ν) := fun ρ i => by rw [sym]; exact mV ρ i
  have mm : ∀ ρ τ : Fin 2, |Gh h a b c d (.inr ρ) (.inr τ)| ≤ 2 * (2 * (e0 * ν)) := fun ρ τ => mark ρ _ _ fun i => mV' τ i
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x U
    have hB : ∀ m ≤ 12 * e0 * ν, m ≤ (12 * e0 + 1) * ν := fun m hm => by linarith
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) fun _ _ _ => abs_nonneg _).trans (hB _ ?_)
    rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    have ev : 0 ≤ e0 * ν := by positivity
    rcases x with i | ρ
    · have := rowV i; have := mV' 0 i; have := mV' 1 i
      simp only [vv]; linarith
    · have hr : ∑ j, |Gh h a b c d (.inr ρ) (.inl j)| ≤ 4 * e0 * ν := by
        have two : ∀ x y : V, ∑ j, |h (some x) (some j) - h (some y) (some j)| ≤ 4 * e0 * ν := fun x y => by
          calc _ ≤ ∑ j, (|h (some x) (some j)| + |h (some y) (some j)|) := Finset.sum_le_sum fun j _ => abs_sub _ _
            _ ≤ _ := by rw [Finset.sum_add_distrib]; linarith [rowV x, rowV y]
        fin_cases ρ
        · change ∑ j, |Gh h a b c d (.inr 0) (.inl j)| ≤ _; simp only [r0]; exact two a b
        · change ∑ j, |Gh h a b c d (.inr 1) (.inl j)| ≤ _; simp only [r1]; exact two c d
      have := mm ρ 0; have := mm ρ 1
      linarith
  · intro i; rw [vv, hm2]; linarith [(h2 i).1]
  · intro k hk
    simp only [mem_insert, mem_singleton, not_or] at hk
    rw [r0]
    exact (abs_sub _ _).trans (by linarith [h1 a k (Ne.symm hk.1), h1 b k (Ne.symm hk.2)])
  · intro k hk
    simp only [mem_insert, mem_singleton, not_or] at hk
    rw [r1]
    exact (abs_sub _ _).trans (by linarith [h1 c k (Ne.symm hk.1), h1 d k (Ne.symm hk.2)])
  · intro k hk
    have hK : Gh h a b c d (.inr 0) (.inr 1) = Gh h a b c d (.inr 0) (.inl c) - Gh h a b c d (.inr 0) (.inl d) := by
      rw [sym, (Gh_row h hs a b c d (.inr 0)).2, sym (.inl c), sym (.inl d)]
    have hc0 : Gh h a b c d (.inr 0) (.inl c) = 0 := by rw [r0, hsy, hac, hsy (some b)]; ring
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl
    · rw [hc0]; simp; positivity
    · rw [hK, hc0]; apply le_of_eq; ring
  · intro k hk
    have hK : Gh h a b c d (.inr 0) (.inr 1) = Gh h a b c d (.inr 1) (.inl a) - Gh h a b c d (.inr 1) (.inl b) := by
      rw [(Gh_row h hs a b c d (.inr 1)).1, sym (.inl a), sym (.inl b)]
    have hc0 : Gh h a b c d (.inr 1) (.inl a) = 0 := by rw [r1, hsy, hca, hsy (some d)]; ring
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl
    · rw [hc0]; simp; positivity
    · rw [hK, hc0]; apply le_of_eq; ring
  · intro k hk
    rw [r0, hm2]
    have x1 := h1 a b hab; have x2 := h1 b a hab.symm
    rw [abs_le] at x1 x2
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl
    · have := (h2 k).1; exact pow_le_pow_left₀ (by positivity) (by linarith [x2.2]) 2
    · have := (h2 k).1
      rw [← neg_sq (h (some a) (some k) - h (some k) (some k))]
      exact pow_le_pow_left₀ (by positivity) (by linarith [x1.2]) 2
  · intro k hk
    rw [r1, hm2]
    have x1 := h1 c d hcd; have x2 := h1 d c hcd.symm
    rw [abs_le] at x1 x2
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl
    · have := (h2 k).1; exact pow_le_pow_left₀ (by positivity) (by linarith [x2.2]) 2
    · have := (h2 k).1
      rw [← neg_sq (h (some c) (some k) - h (some k) (some k))]
      exact pow_le_pow_left₀ (by positivity) (by linarith [x1.2]) 2

end
end Dense
