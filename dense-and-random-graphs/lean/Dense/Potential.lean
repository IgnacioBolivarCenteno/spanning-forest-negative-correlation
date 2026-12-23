import Dense.Forest

/-!
# Potentials on a dense graph

`lap w x` is the Laplacian. If any two vertices have common weighted neighbours of total weight at least `c`, then a potential with
`|lap w x| ≤ ρ` has oscillation at most `2 ρ / c`. This gives the entries of the inverse of the bordered Laplacian: `1 / deg` on the
diagonal and `O(1/n²)` elsewhere. No eigenvalues are used.
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Matrix

namespace Dense
universe u
section
variable {V : Type u} [Fintype V]

def lap (w : V → V → ℝ) (x : V → ℝ) (i : V) : ℝ := ∑ j, w i j * (x i - x j)

theorem osc_bound {w : V → V → ℝ} (hw : ∀ i j, 0 ≤ w i j) {c : ℝ} (hc : 0 < c) (hov : ∀ i k, c ≤ ∑ j, min (w i j) (w k j))
    {x : V → ℝ} {ρ : ℝ} (hx : ∀ i, |lap w x i| ≤ ρ) (i k : V) : x i - x k ≤ 2 * ρ / c := by
  have : Nonempty V := ⟨i⟩
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image univ x ⟨i, mem_univ _⟩
  obtain ⟨l, -, hl⟩ := Finset.exists_min_image univ x ⟨i, mem_univ _⟩
  have h1 : (x m - x l) * ∑ j, min (w m j) (w l j) ≤ lap w x m - lap w x l := by
    rw [lap, lap, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have a1 : 0 ≤ x m - x j := sub_nonneg.2 (hm j (mem_univ _))
    have a2 : 0 ≤ x j - x l := sub_nonneg.2 (hl j (mem_univ _))
    nlinarith [mul_le_mul_of_nonneg_left (min_le_left (w m j) (w l j)) a1, mul_le_mul_of_nonneg_left (min_le_right (w m j) (w l j)) a2]
  have h2 : (x m - x l) * c ≤ 2 * ρ := by
    have a0 : 0 ≤ x m - x l := sub_nonneg.2 (hm l (mem_univ _))
    have a1 := mul_le_mul_of_nonneg_left (hov m l) a0
    have a2 := (abs_le.1 (hx m)).2
    have a3 := (abs_le.1 (hx l)).1
    linarith
  rw [le_div_iff₀ hc]
  refine le_trans ?_ h2
  gcongr
  · exact hm i (mem_univ _)
  · exact hl k (mem_univ _)

/-- The two properties of the weights that the estimates use: potentials with small Laplacian are almost constant, and degrees are at least `c`. -/
def Osc (w : V → V → ℝ) (c : ℝ) : Prop :=
  (∀ (x : V → ℝ) (ρ : ℝ), (∀ i, |lap w x i| ≤ ρ) → ∀ i k, x i - x k ≤ 2 * ρ / c) ∧ ∀ i, c ≤ ∑ k, w i k

theorem osc_of_overlap {w : V → V → ℝ} (hw : ∀ i j, 0 ≤ w i j) {c : ℝ} (hc : 0 < c) (hov : ∀ i k, c ≤ ∑ j, min (w i j) (w k j)) : Osc w c :=
  ⟨fun x ρ hx i k => osc_bound hw hc hov hx i k, fun i => by simpa using hov i i⟩

theorem sum_lap {w : V → V → ℝ} (hs : ∀ i j, w i j = w j i) (x : V → ℝ) : ∑ i, lap w x i = 0 := by
  have h1 : ∑ i, lap w x i = ∑ i, ∑ j, w i j * (x j - x i) := by
    simp only [lap]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs]
  have h2 : ∑ i, lap w x i = - ∑ i, ∑ j, w i j * (x j - x i) := by
    simp only [lap, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  linarith

variable [DecidableEq V]

/-- Total weight of the edges of `L` between `i` and `j`. -/
def wL : List (Ed V) → V → V → ℝ
  | [], _, _ => 0
  | e :: L, i, j => wL L i j + e.w * ((if e.a = i ∧ e.b = j then 1 else 0) + if e.a = j ∧ e.b = i then 1 else 0)

theorem wL_symm (L : List (Ed V)) (i j : V) : wL L i j = wL L j i := by
  induction L with
  | nil => rfl
  | cons e L ih => simp only [wL, ih]; ring

theorem wL_nonneg (L : List (Ed V)) (hw : ∀ e ∈ L, 0 ≤ e.w) (i j : V) : 0 ≤ wL L i j := by
  induction L with
  | nil => exact le_rfl
  | cons e L ih =>
    have h1 := ih fun e' h => hw e' (by simp [h])
    have h2 := hw e (by simp)
    simp only [wL]
    split_ifs <;> simp <;> linarith

theorem LL_mulVec (p : V → ℝ) (L : List (Ed V)) (x : Option V → ℝ) :
    (∀ i, (LL p L *ᵥ x) (some i) = lap (wL L) (fun j => x (some j)) i + p i * x none) ∧
    (LL p L *ᵥ x) none = ∑ i, p i * x (some i) := by
  induction L with
  | nil => simp [LL, bs, Matrix.mulVec, dotProduct, Fintype.sum_option, lap, wL]
  | cons e L ih =>
    have h1 : ∀ i, ((e.w • vecMulVec (bv (some e.a) (some e.b)) (bv (some e.a) (some e.b))) *ᵥ x) i =
        e.w * bv (some e.a) (some e.b) i * (x (some e.a) - x (some e.b)) := by
      intro i
      simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
      have : ∀ j, e.w * (bv (some e.a) (some e.b) i * bv (some e.a) (some e.b) j) * x j =
          e.w * bv (some e.a) (some e.b) i * (bv (some e.a) (some e.b) j * x j) := fun j => by ring
      simp only [this, ← Finset.mul_sum]
      congr 1
      simp [bv, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]
    constructor
    · intro i
      rw [LL, Matrix.add_mulVec, Pi.add_apply, ih.1 i, h1]
      simp only [lap, wL, add_mul, Finset.sum_add_distrib]
      have h2 : ∑ j, e.w * ((if e.a = i ∧ e.b = j then 1 else 0) + if e.a = j ∧ e.b = i then 1 else 0) * (x (some i) - x (some j)) =
          e.w * bv (some e.a) (some e.b) (some i) * (x (some e.a) - x (some e.b)) := by
        simp only [mul_add, add_mul, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
        by_cases ha : e.a = i <;> by_cases hb : e.b = i
        · simp [ha, hb, bv, Pi.single_apply]
        · simp [ha, hb, Ne.symm hb, bv, Pi.single_apply]
        · simp [ha, hb, Ne.symm ha, bv, Pi.single_apply]; ring
        · simp [ha, hb, Ne.symm ha, Ne.symm hb, bv, Pi.single_apply]
      rw [← h2]; ring
    · rw [LL, Matrix.add_mulVec, Pi.add_apply, ih.2, h1]
      simp [bv]

theorem LL_symm (p : V → ℝ) (L : List (Ed V)) : (LL p L)ᵀ = LL p L := by
  induction L with
  | nil => ext i j; cases i <;> cases j <;> rfl
  | cons e L ih =>
    rw [LL, transpose_add, ih, transpose_smul]; congr 2
    ext i j; simp [vecMulVec_apply, mul_comm]

/-- The bordered Laplacian is invertible. -/
theorem LL_det {p : V → ℝ} {L : List (Ed V)} (hp : ∑ i, p i = 1) (hw : ∀ i j, 0 ≤ wL L i j) {c : ℝ} (hc : 0 < c)
    (hov : Osc (wL L) c) : (LL p L).det ≠ 0 := by
  intro h
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  obtain ⟨h1, h2⟩ := LL_mulVec p L x
  rw [hx] at h1 h2
  have h3 : x none = 0 := by
    have : ∑ i, ((0 : Option V → ℝ) (some i)) = ∑ i, (lap (wL L) (fun j => x (some j)) i + p i * x none) :=
      Finset.sum_congr rfl fun i _ => h1 i
    rw [Finset.sum_add_distrib, sum_lap (wL_symm L), ← Finset.sum_mul, hp] at this
    simpa using this.symm
  have h4 : ∀ i k, x (some i) - x (some k) ≤ 0 := by
    intro i k
    have := hov.1 (fun j => x (some j)) 0 (fun i => by
      have := h1 i; rw [h3, mul_zero, add_zero] at this; rw [← this]; simp) i k
    simpa using this
  apply hx0
  funext o
  rcases o with _ | i
  · exact h3
  · have h5 : ∀ k, x (some k) = x (some i) := fun k => le_antisymm (by linarith [h4 k i]) (by linarith [h4 i k])
    have h6 : (0 : ℝ) = x (some i) := by
      have : ∑ k, p k * x (some k) = x (some i) := by
        simp only [h5, ← Finset.sum_mul, hp, one_mul]
      rw [← this, ← h2]; rfl
    exact h6.symm

/-- **Entries of the inverse.** `h` is the inverse of the bordered Laplacian, `d` a lower bound for the degrees. -/
theorem green_bound {p : V → ℝ} {L : List (Ed V)} (hp : ∑ i, p i = 1) (hw : ∀ i j, 0 ≤ wL L i j) {c : ℝ} (hc : 0 < c)
    (hov : Osc (wL L) c) (hdiag : ∀ i, wL L i i = 0) {M P : ℝ}
    (hM : ∀ i j, wL L i j ≤ M) (hP : ∀ i, |p i| ≤ P) {h : Matrix (Option V) (Option V) ℝ} (hh : LL p L * h = 1) (i j : V) :
    |h (some i) (some j) - if i = j then (∑ k, wL L j k)⁻¹ else 0| ≤ (Fintype.card V * P) * (2 * (P + M / c) / c) + P / c ∧
    h none (some j) = 1 := by
  set d := ∑ k, wL L j k with hd
  have hdc : c ≤ d := hov.2 j
  have hd0 : 0 < d := hc.trans_le hdc
  have hP0 : 0 ≤ P := (abs_nonneg _).trans (hP j)
  have hM0 : 0 ≤ M := (hw j j).trans (hM j j)
  let x : Option V → ℝ := fun o => h o (some j)
  have hx : LL p L *ᵥ x = Pi.single (some j) 1 := by
    funext o
    have := congrFun (congrFun hh o) (some j)
    rw [Matrix.mul_apply] at this
    rw [Matrix.mulVec, dotProduct, this, Matrix.one_apply, Pi.single_apply]
  obtain ⟨h1, h2⟩ := LL_mulVec p L x
  rw [hx] at h1 h2
  have h3 : x none = 1 := by
    have : ∑ i, (Pi.single (some j) (1 : ℝ) : Option V → ℝ) (some i) =
        ∑ i, (lap (wL L) (fun j => x (some j)) i + p i * x none) := Finset.sum_congr rfl fun i _ => h1 i
    rw [Finset.sum_add_distrib, sum_lap (wL_symm L), ← Finset.sum_mul, hp] at this
    simpa [Pi.single_apply] using this.symm
  refine ⟨?_, h3⟩
  let y : V → ℝ := fun i => x (some i) - if i = j then d⁻¹ else 0
  have hy : ∀ i, |lap (wL L) y i| ≤ P + M / c := by
    intro i
    have e1 : lap (wL L) y i = lap (wL L) (fun j => x (some j)) i - ((if i = j then 1 else 0) - wL L i j * d⁻¹) := by
      have : lap (wL L) y i = lap (wL L) (fun j => x (some j)) i -
          ∑ k, wL L i k * ((if i = j then d⁻¹ else 0) - if k = j then d⁻¹ else 0) := by
        simp only [lap, y, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [this]; congr 1
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ, if_true]
      congr 1
      split_ifs with hij
      · subst hij; rw [← Finset.sum_mul, ← hd]; exact mul_inv_cancel₀ hd0.ne'
      · simp
    have e2 := h1 i
    rw [h3, mul_one, Pi.single_apply] at e2
    have e3 : lap (wL L) y i = wL L i j * d⁻¹ - p i := by
      rw [e1]
      simp only [Option.some.injEq] at e2
      linarith
    rw [e3]
    have e4 : 0 ≤ wL L i j * d⁻¹ := mul_nonneg (hw i j) (inv_nonneg.2 hd0.le)
    have e5 : wL L i j * d⁻¹ ≤ M / c := by
      rw [div_eq_mul_inv]
      exact mul_le_mul (hM i j) (inv_anti₀ hc hdc) (inv_nonneg.2 hd0.le) hM0
    calc |wL L i j * d⁻¹ - p i| ≤ |wL L i j * d⁻¹| + |p i| := abs_sub _ _
      _ ≤ M / c + P := add_le_add (by rwa [abs_of_nonneg e4]) (hP i)
      _ = P + M / c := add_comm _ _
  have hosc : ∀ k, |y i - y k| ≤ 2 * (P + M / c) / c := fun k => abs_le.2
    ⟨by linarith [hov.1 y _ hy k i], hov.1 y _ hy i k⟩
  have e6 : y i = ∑ k, p k * (y i - y k) - p j * d⁻¹ := by
    have a1 : ∑ k, p k * y k = - (p j * d⁻¹) := by
      have : ∑ k, p k * x (some k) = 0 := by rw [← h2]; simp
      simp only [y, mul_sub, Finset.sum_sub_distrib, this, mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ, if_true]
      ring
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, a1]; ring
  change |y i| ≤ _
  rw [e6]
  have e7 : |∑ k, p k * (y i - y k)| ≤ (Fintype.card V * P) * (2 * (P + M / c) / c) := by
    calc |∑ k, p k * (y i - y k)| ≤ ∑ k, |p k * (y i - y k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : V, P * (2 * (P + M / c) / c) := Finset.sum_le_sum fun k _ => by
          rw [abs_mul]; exact mul_le_mul (hP k) (hosc k) (abs_nonneg _) hP0
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have e8 : |p j * d⁻¹| ≤ P / c := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hd0), div_eq_mul_inv]
    exact mul_le_mul (hP j) (inv_anti₀ hc hdc) (inv_nonneg.2 hd0.le) hP0
  exact (abs_sub _ _).trans (add_le_add e7 e8)

end
end Dense
