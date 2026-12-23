import Dense.SimpleGraphs
import Dense.Examples
import Dense.Eigenvalue

/-!
# Theorems 1.1 (a) and 2.1 of the paper

They are derived from `Dense.overlap_strict` and `Dense.criterion_strict`, by means of the facts that Mathlib's definitions agree with those of `Network`.
-/

open Finset ForestCorrelations Dense Matrix
open scoped Classical
set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace Paper
universe u
variable {V : Type u}

namespace WGraph
variable (Γ : WGraph V) [Fintype V]

theorem simp_net : Simple (MathlibForm.net Γ.gr) := MathlibForm.simple_net _

theorem wt_del (e f : Γ.gr.edgeSet) (i j : V) :
    Dense.wt (MathlibForm.net Γ.gr) (del (fun g => Γ.wt g.1) e f) i j = Γ.H e.1 f.1 i j := by
  unfold H
  by_cases h : 0 < Γ.w i j
  · let g : Γ.gr.edgeSet := ⟨s(i, j), h⟩
    have hl : Link (MathlibForm.net Γ.gr) g i j := (MathlibForm.link_iff _ g i j).2 rfl
    rw [Examples.wt_link _ _ Γ.simp_net hl, Examples.del_apply]
    have h5 : (g = e ∨ g = f) ↔ (s(i, j) = e.1 ∨ s(i, j) = f.1) := or_congr Subtype.ext_iff Subtype.ext_iff
    by_cases h6 : g = e ∨ g = f
    · rw [if_pos h6, if_pos (h5.1 h6)]
    · rw [if_neg h6, if_neg fun h => h6 (h5.2 h)]; rfl
  · have h0 : Γ.w i j = 0 := le_antisymm (not_lt.1 h) (Γ.nonneg i j)
    rw [Examples.wt_nolink, h0, ite_self]
    intro g hg
    have h2 := g.2
    rw [(MathlibForm.link_iff _ g i j).1 hg] at h2
    exact h h2

theorem wt_all (i j : V) : Dense.wt (MathlibForm.net Γ.gr) (fun g => Γ.wt g.1) i j = Γ.w i j := by
  by_cases h : 0 < Γ.w i j
  · let g : Γ.gr.edgeSet := ⟨s(i, j), h⟩
    exact Examples.wt_link _ _ Γ.simp_net (g := g) ((MathlibForm.link_iff _ g i j).2 rfl)
  · have h0 : Γ.w i j = 0 := le_antisymm (not_lt.1 h) (Γ.nonneg i j)
    rw [Examples.wt_nolink, h0]
    intro g hg
    have h2 := g.2
    rw [(MathlibForm.link_iff _ g i j).1 hg] at h2
    exact h h2

theorem L_eq : Eigenvalue.L (MathlibForm.net Γ.gr) (fun g => Γ.wt g.1) = Γ.L := by
  ext i j
  simp only [Eigenvalue.L, L, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply, wt_all]
  by_cases h : i = j
  · subst h; simp [Γ.diag]
  · simp [h]

theorem wt_pos (g : Γ.gr.edgeSet) : 0 < Γ.wt g.1 := by
  obtain ⟨e, he⟩ := g
  induction e using Sym2.ind with
  | _ x y => exact he

theorem ends {a b : V} (h : s(a, b) ∈ Γ.gr.edgeSet) :
    ((MathlibForm.net Γ.gr).src ⟨s(a, b), h⟩ = a ∧ (MathlibForm.net Γ.gr).dst ⟨s(a, b), h⟩ = b) ∨ ((MathlibForm.net Γ.gr).src ⟨s(a, b), h⟩ = b ∧ (MathlibForm.net Γ.gr).dst ⟨s(a, b), h⟩ = a) :=
  Sym2.eq_iff.1 (MathlibForm.pr_spec s(a, b))

theorem ends_set {a b : V} (h : s(a, b) ∈ Γ.gr.edgeSet) :
    ({(MathlibForm.net Γ.gr).src ⟨s(a, b), h⟩, (MathlibForm.net Γ.gr).dst ⟨s(a, b), h⟩} : Finset V) = {a, b} := by
  rcases Γ.ends h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, Finset.pair_comm]

/-- `λ₂ ≥ c > 0`: every eigenvector with sum 0 has an eigenvalue `≥ c` -/
theorem of_lam2 {c : ℝ} (hc : 0 < c) (h2 : 2 ≤ Fintype.card V) (h : c ≤ Γ.lam2 h2) (μ : ℝ) (x : V → ℝ) (hx : x ≠ 0) (hs : ∑ i, x i = 0)
    (hL : Γ.L *ᵥ x = μ • x) : c ≤ μ := by
  by_contra hμ
  have hμ := not_le.1 hμ
  set hh := Γ.L_herm
  set b := hh.eigenvectorBasis with hb
  -- all eigenvalues but the last are `≥ c`
  let q : Fintype.card V = Fintype.card V := rfl
  obtain ⟨k0, hk0⟩ : ∃ k0 : V, ∀ k, k ≠ k0 → c ≤ hh.eigenvalues k := by
    let σ := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    refine ⟨σ ⟨Fintype.card V - 1, by omega⟩, fun k hk => h.trans ?_⟩
    apply hh.eigenvalues₀_antitone
    have h3 : σ.symm k ≠ ⟨Fintype.card V - 1, by omega⟩ := fun h => hk (by rw [← h, Equiv.apply_symm_apply])
    have h4 := (σ.symm k).2
    have h5 : (σ.symm k).1 ≠ Fintype.card V - 1 := fun h => h3 (Fin.ext h)
    exact Fin.le_def.2 (by change (σ.symm k).1 ≤ Fintype.card V - 2; omega)
  -- an eigenvector for another eigenvalue is orthogonal to `b k`
  have orth : ∀ (ν : ℝ) (y : V → ℝ), Γ.L *ᵥ y = ν • y → ∀ k, hh.eigenvalues k ≠ ν → (b k : V → ℝ) ⬝ᵥ y = 0 := by
    intro ν y hy k hk
    have e1 : (b k : V → ℝ) ⬝ᵥ (Γ.L *ᵥ y) = hh.eigenvalues k * ((b k : V → ℝ) ⬝ᵥ y) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, show Γ.Lᵀ = Γ.L from by rw [← conjTranspose_eq_transpose_of_trivial]; exact hh,
        hh.mulVec_eigenvectorBasis k, smul_dotProduct, smul_eq_mul]
    rw [hy, dotProduct_smul, smul_eq_mul] at e1
    have e2 : (hh.eigenvalues k - ν) * ((b k : V → ℝ) ⬝ᵥ y) = 0 := by linarith
    exact (mul_eq_zero.1 e2).resolve_left (sub_ne_zero.2 hk)
  have h1L : Γ.L *ᵥ (fun _ => 1) = (0 : ℝ) • (fun _ => (1 : ℝ)) := by
    ext i
    have := Eigenvalue.L_mul (MathlibForm.net Γ.gr) (fun g => Γ.wt g.1) (fun _ => 1) i
    rw [L_eq] at this
    rw [this]; simp
  have ox : ∀ k, k ≠ k0 → (b k : V → ℝ) ⬝ᵥ x = 0 := fun k hk => orth μ x hL k (ne_of_gt (hμ.trans_le (hk0 k hk)))
  have o1 : ∀ k, k ≠ k0 → (b k : V → ℝ) ⬝ᵥ (fun _ => (1 : ℝ)) = 0 := fun k hk => orth 0 _ h1L k (ne_of_gt (hc.trans_le (hk0 k hk)))
  have inn : ∀ (k : V) (y : V → ℝ), inner ℝ (b k) (WithLp.toLp 2 y) = (b k : V → ℝ) ⬝ᵥ y := by
    intro k y; simp [PiLp.inner_apply, dotProduct, mul_comm]
  have par : ∀ y z : V → ℝ, y ⬝ᵥ z = ∑ k, ((b k : V → ℝ) ⬝ᵥ y) * ((b k : V → ℝ) ⬝ᵥ z) := by
    intro y z
    have h5 := b.sum_inner_mul_inner (WithLp.toLp 2 y) (WithLp.toLp 2 z)
    rw [show inner ℝ (WithLp.toLp 2 y) (WithLp.toLp 2 z) = y ⬝ᵥ z from by simp [PiLp.inner_apply, dotProduct, mul_comm]] at h5
    rw [← h5]
    apply Finset.sum_congr rfl; intro k _
    rw [real_inner_comm, inn, inn]
  have one : ∀ y z : V → ℝ, (∀ k, k ≠ k0 → (b k : V → ℝ) ⬝ᵥ y = 0) → y ⬝ᵥ z = ((b k0 : V → ℝ) ⬝ᵥ y) * ((b k0 : V → ℝ) ⬝ᵥ z) := by
    intro y z hy
    rw [par, Finset.sum_eq_single k0]
    · intro k _ hk; rw [hy k hk, zero_mul]
    · intro h; exact absurd (mem_univ _) h
  have z1 := one x (fun _ => 1) ox
  have z2 := one x x ox
  have z3 := one (fun _ => 1) (fun _ => 1) o1
  have s1 : x ⬝ᵥ (fun _ => (1 : ℝ)) = 0 := by simpa [dotProduct] using hs
  have s3 : (fun _ : V => (1 : ℝ)) ⬝ᵥ (fun _ => 1) = Fintype.card V := by simp [dotProduct]
  rw [s1] at z1; rw [s3] at z3
  rcases mul_eq_zero.1 z1.symm with h6 | h6
  · rw [h6, zero_mul] at z2; exact hx (dotProduct_self_eq_zero.1 z2)
  · rw [h6, zero_mul] at z3
    have : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast (by omega : Fintype.card V ≠ 0)
    exact this z3

theorem L_quad (x : V → ℝ) : x ⬝ᵥ (Γ.L *ᵥ x) = (∑ i, ∑ j, Γ.w i j * (x i - x j) ^ 2) / 2 := by
  have h1 : x ⬝ᵥ (Γ.L *ᵥ x) = ∑ i, ∑ j, Γ.w i j * (x i * (x i - x j)) := by
    unfold dotProduct
    apply Finset.sum_congr rfl; intro i _
    rw [← L_eq, Eigenvalue.L_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [wt_all]; ring
  have h2 : ∑ i, ∑ j, Γ.w i j * (x i * (x i - x j)) = ∑ i, ∑ j, Γ.w i j * (x j * (x j - x i)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
    rw [Γ.symm j i]
  have h3 : ∑ i, ∑ j, Γ.w i j * (x i - x j) ^ 2 = ∑ i, ∑ j, Γ.w i j * (x i * (x i - x j)) + ∑ i, ∑ j, Γ.w i j * (x j * (x j - x i)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  rw [h1, h3, ← h2]; ring

/-- the converse: if every eigenvector with sum 0 has an eigenvalue `≥ c`, then `λ₂ ≥ c` -/
theorem lam2_of {c : ℝ} (h2 : 2 ≤ Fintype.card V)
    (H : ∀ (μ : ℝ) (x : V → ℝ), x ≠ 0 → ∑ i, x i = 0 → Γ.L *ᵥ x = μ • x → c ≤ μ) : c ≤ Γ.lam2 h2 := by
  by_contra hlt
  have hlt := not_le.1 hlt
  set hh := Γ.L_herm
  set b := hh.eigenvectorBasis with hb
  let σ := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let i : V := σ ⟨Fintype.card V - 2, by omega⟩
  let j : V := σ ⟨Fintype.card V - 1, by omega⟩
  have hij : i ≠ j := fun h => by
    have := congrArg Fin.val (σ.injective h); simp only at this; omega
  have ei : hh.eigenvalues i < c := by
    have : hh.eigenvalues i = Γ.lam2 h2 := by
      unfold lam2; change hh.eigenvalues₀ (σ.symm (σ _)) = _; rw [Equiv.symm_apply_apply]
    rw [this]; exact hlt
  have ej : hh.eigenvalues j < c := by
    refine lt_of_le_of_lt ?_ ei
    change hh.eigenvalues₀ (σ.symm (σ _)) ≤ hh.eigenvalues₀ (σ.symm (σ _))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact hh.eigenvalues₀_antitone (Fin.le_def.2 (by simp only; omega))
  have ne0 : ∀ k, (b k : V → ℝ) ≠ 0 := by
    intro k h0
    apply b.orthonormal.ne_zero k; ext l; exact congrFun h0 l
  have hm : ∀ k, Γ.L *ᵥ (b k : V → ℝ) = hh.eigenvalues k • (b k : V → ℝ) := fun k => hh.mulVec_eigenvectorBasis k
  -- the sum over `L y` is 0, so an eigenvector with sum `≠ 0` belongs to the eigenvalue 0
  have z : ∀ k, hh.eigenvalues k < c → ∑ l, (b k : V → ℝ) l ≠ 0 ∧ hh.eigenvalues k = 0 := by
    intro k hk
    have h1 : ∑ l, (b k : V → ℝ) l ≠ 0 := fun h => absurd (H _ _ (ne0 k) h (hm k)) (not_le.2 hk)
    refine ⟨h1, ?_⟩
    have h3 := Eigenvalue.L_sum (MathlibForm.net Γ.gr) (fun g => Γ.wt g.1) (b k : V → ℝ)
    rw [L_eq, hm k] at h3
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at h3
    exact (mul_eq_zero.1 h3).resolve_right h1
  obtain ⟨si, zi⟩ := z i ei
  obtain ⟨sj, zj⟩ := z j ej
  set p := ∑ l, (b i : V → ℝ) l
  set q := ∑ l, (b j : V → ℝ) l
  let y : V → ℝ := q • (b i : V → ℝ) - p • (b j : V → ℝ)
  have y0 : y ≠ 0 := by
    intro h0
    have h4 : q • b i - p • b j = 0 := by ext l; exact congrFun h0 l
    have h5 : inner ℝ (b i) (q • b i - p • b j) = q := by
      rw [inner_sub_right, inner_smul_right, inner_smul_right, b.orthonormal.2 hij, real_inner_self_eq_norm_sq, b.orthonormal.1 i]; simp
    rw [h4, inner_zero_right] at h5; exact sj h5.symm
  have ys : ∑ l, y l = 0 := by
    simp only [y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change q * p - p * q = 0; ring
  have yL : Γ.L *ᵥ y = (0 : ℝ) • y := by
    simp only [y, mulVec_sub, mulVec_smul, hm, zi, zj, zero_smul, smul_zero, sub_zero]
  have := H 0 y y0 ys yL
  rw [zi] at ei; linarith

/-- the hypothesis of the theorems, `δ n Σ x_i² ≤ Σ_ij w_ij (x_i - x_j)²` for all `x` with sum 0 (each edge once), is `λ₂ ≥ δ n` -/
theorem lam2_iff {c : ℝ} (hc : 0 < c) (h2 : 2 ≤ Fintype.card V) : c ≤ Γ.lam2 h2 ↔
    ∀ x : V → ℝ, ∑ i, x i = 0 → c * ∑ i, x i ^ 2 ≤ (∑ i, ∑ j, Γ.w i j * (x i - x j) ^ 2) / 2 := by
  have h := Eigenvalue.poincare_iff (MathlibForm.net Γ.gr) (fun g => Γ.wt g.1) c
  rw [L_eq] at h
  have h3 : ∀ x : V → ℝ, ∑ g : Γ.gr.edgeSet, Γ.wt g.1 * (x ((MathlibForm.net Γ.gr).src g) - x ((MathlibForm.net Γ.gr).dst g)) ^ 2 = (∑ i, ∑ j, Γ.w i j * (x i - x j) ^ 2) / 2 := by
    intro x; rw [← Eigenvalue.quad, L_eq, L_quad]
  simp only [h3] at h
  rw [h]
  exact ⟨fun h1 μ x => Γ.of_lam2 hc h2 h1 μ x, Γ.lam2_of h2⟩

theorem snc_P (e f : Γ.gr.edgeSet) (h : SNC (MathlibForm.net Γ.gr) (fun g => Γ.wt g.1) e f) :
    Γ.P (fun F => e.1 ∈ F ∧ f.1 ∈ F) < Γ.P (fun F => e.1 ∈ F) * Γ.P (fun F => f.1 ∈ F) := by
  have hw : ∀ e ∈ Γ.gr.edgeSet, 0 ≤ Γ.wt e := fun e he => (Γ.wt_pos ⟨e, he⟩).le
  have h1 := (MathlibForm.snc_iff Γ.gr Γ.wt hw e f).1 h
  have hZ := MathlibForm.total_pos Γ.gr Γ.wt hw
  unfold MathlibForm.forests at h1 hZ
  unfold P forests
  rw [div_mul_div_comm, div_lt_div_iff₀ hZ (mul_pos hZ hZ), ← mul_assoc]
  have h9 := mul_lt_mul_of_pos_right h1 hZ
  convert h9

end WGraph

/-- **Theorem 2.1 of the paper.** -/
theorem theorem_2_1 : Theorem_2_1.{u} := by
  intro δ M hδ _
  obtain ⟨n₀, C₀, h⟩ := criterion_strict.{u, u} δ M hδ
  refine ⟨n₀, C₀, fun V _ G h2 hn hM hgap a b c d hab hcd hne hor => ?_⟩
  let e : G.gr.edgeSet := ⟨s(a, b), hab⟩
  let f : G.gr.edgeSet := ⟨s(c, d), hcd⟩
  have hef : e ≠ f := fun h => hne (congrArg Subtype.val h)
  have hn0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have Hs : ∀ i j, G.H s(a, b) s(c, d) i j = G.H s(a, b) s(c, d) j i := fun i j => by
    unfold WGraph.H; rw [Sym2.eq_swap, G.symm]
  refine G.snc_P e f (h (MathlibForm.net G.gr) (fun g => G.wt g.1) e f (fun g => (G.wt_pos g).le) (G.wt_pos e) (G.wt_pos f) hef
    (fun x y => by rw [G.wt_all]; exact hM x y) hn ?_ ?_)
  · rw [Eigenvalue.poincare_iff, G.L_eq]
    exact G.of_lam2 (mul_pos hδ hn0) h2 hgap
  · rcases hor with hor | hor
    · left
      unfold Meet
      rcases G.ends hab with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;> rcases G.ends hcd with ⟨p3, p4⟩ | ⟨p3, p4⟩ <;>
        (change (MathlibForm.net G.gr).src ⟨s(a, b), hab⟩ = (MathlibForm.net G.gr).src ⟨s(c, d), hcd⟩ ∨ _ = (MathlibForm.net G.gr).dst ⟨s(c, d), hcd⟩ ∨
          (MathlibForm.net G.gr).dst ⟨s(a, b), hab⟩ = _ ∨ _; rw [p1, p2, p3, p4]; tauto)
    · right
      simp only [G.wt_del]
      have q1 := G.ends_set hab; have q2 := G.ends_set hcd
      change C₀ ≤ (Fintype.card V : ℝ) ^ 2 * (∑ i ∈ {(MathlibForm.net G.gr).src ⟨s(a, b), hab⟩, (MathlibForm.net G.gr).dst ⟨s(a, b), hab⟩},
        ∑ k ∈ {(MathlibForm.net G.gr).src ⟨s(c, d), hcd⟩, (MathlibForm.net G.gr).dst ⟨s(c, d), hcd⟩}, G.H s(a, b) s(c, d) k i) +
        ∑ i ∈ {(MathlibForm.net G.gr).src ⟨s(a, b), hab⟩, (MathlibForm.net G.gr).dst ⟨s(a, b), hab⟩},
        ∑ k ∈ {(MathlibForm.net G.gr).src ⟨s(c, d), hcd⟩, (MathlibForm.net G.gr).dst ⟨s(c, d), hcd⟩}, ∑ j, G.H s(a, b) s(c, d) i j * G.H s(a, b) s(c, d) k j
      rw [q1, q2]
      refine hor.trans (le_of_eq ?_)
      congr 1
      · congr 1; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => Hs i k
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by rw [Hs j k]

/-- **Theorem 1.1 (a) of the paper, first sentence.** -/
theorem theorem_1_1_a : Theorem_1_1_a.{u} := by
  intro δ m M hδ hm
  obtain ⟨n₀, h⟩ := overlap_strict.{u, u} (m * δ) (max M 0) (mul_pos hm hδ)
  refine ⟨n₀, fun V _ G hn hw hc a b c d hab hcd hne => ?_⟩
  refine G.snc_P ⟨s(a, b), hab⟩ ⟨s(c, d), hcd⟩ (h (MathlibForm.net G.gr) (fun g => G.wt g.1) (fun g => (G.wt_pos g).le) (fun x y => ?_) hn (fun x y => ?_) _ _
    (fun h => hne (congrArg Subtype.val h)) (G.wt_pos _) (G.wt_pos _))
  · rw [G.wt_all]
    by_cases hp : 0 < G.w x y
    · exact (hw x y hp).2.trans (le_max_left _ _)
    · exact (not_lt.1 hp).trans (le_max_right _ _)
  · simp only [G.wt_all]
    obtain ⟨y', hy'⟩ : ∃ y', x ≠ y' ∧ ((univ.filter fun z => 0 < G.w x z ∧ 0 < G.w y' z) ⊆ univ.filter fun z => 0 < G.w x z ∧ 0 < G.w y z) := by
      by_cases hxy : x = y
      · subst hxy
        have hab' : a ≠ b := fun h => by rw [h, G.diag] at hab; exact lt_irrefl _ hab
        obtain ⟨y', hy'⟩ : ∃ y', x ≠ y' := by
          by_cases h : x = a
          · exact ⟨b, h ▸ hab'⟩
          · exact ⟨a, h⟩
        exact ⟨y', hy', fun z hz => by simp only [mem_filter, mem_univ, true_and] at hz ⊢; exact ⟨hz.1, hz.1⟩⟩
      · exact ⟨y, hxy, subset_rfl⟩
    have h1 : δ * Fintype.card V ≤ ((univ.filter fun z => 0 < G.w x z ∧ 0 < G.w y z).card : ℝ) :=
      (hc x y' hy'.1).trans (by exact_mod_cast Finset.card_le_card hy'.2)
    have h2 : ∑ z, (if 0 < G.w x z ∧ 0 < G.w y z then m else 0) ≤ ∑ z, min (G.w x z) (G.w y z) := by
      apply Finset.sum_le_sum; intro z _
      split_ifs with hz
      · exact le_min (hw x z hz.1).1 (hw y z hz.2).1
      · exact le_min (G.nonneg _ _) (G.nonneg _ _)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at h2
    calc _ = m * (δ * Fintype.card V) := by ring
      _ ≤ m * _ := mul_le_mul_of_nonneg_left h1 hm.le
      _ = _ := mul_comm _ _
      _ ≤ _ := h2

/-- **Theorem 1.1 (a) of the paper, second sentence.** -/
theorem theorem_1_1_a_degree : Theorem_1_1_a_degree.{u} := by
  intro δ m M hδ hm
  obtain ⟨n₀, h⟩ := theorem_1_1_a.{u} (2 * δ) m M (by positivity) hm
  refine ⟨n₀, fun V _ G hn hw hd => h V G hn hw fun x y _ => ?_⟩
  have h1 := Finset.card_union_add_card_inter (univ.filter fun z => 0 < G.w x z) (univ.filter fun z => 0 < G.w y z)
  have h2 := Finset.card_le_univ ((univ.filter fun z => 0 < G.w x z) ∪ univ.filter fun z => 0 < G.w y z)
  rw [← Finset.filter_and] at h1
  have h3 : ((univ.filter fun z => 0 < G.w x z).card : ℝ) + (univ.filter fun z => 0 < G.w y z).card ≤
      Fintype.card V + (univ.filter fun z => 0 < G.w x z ∧ 0 < G.w y z).card := by exact_mod_cast (by omega)
  linarith [hd x, hd y]

/-- the complete graph with all weights 1 -/
def one (n : ℕ) : WGraph (Fin n) := ⟨fun i j => if i = j then 0 else 1, fun i j => by simp only [eq_comm], fun i => if_pos rfl, fun i j => by split_ifs <;> norm_num⟩

theorem one_lam2 (n : ℕ) (h2 : 2 ≤ Fintype.card (Fin n)) : (1 : ℝ) * Fintype.card (Fin n) ≤ (one n).lam2 h2 := by
  have hn : (0 : ℝ) < Fintype.card (Fin n) := by exact_mod_cast (by omega : 0 < Fintype.card (Fin n))
  rw [one_mul, (one n).lam2_iff hn h2]
  intro x hx
  have h1 : ∀ i j, (one n).w i j * (x i - x j) ^ 2 = x i ^ 2 + x j ^ 2 - 2 * x i * x j := by
    intro i j; simp only [one]; split_ifs with h
    · subst h; ring
    · ring
  have h3 : ∀ i, ∑ j, 2 * x i * x j = 0 := fun i => by rw [← Finset.mul_sum, hx, mul_zero]
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, h3, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  linarith

/-- All hypotheses of `Theorem_2_1` hold for `K_n` with weights 1 and the edges `01`, `23` (no common end), `δ = M = 1`, any `C₀`, `n ≥ max(4, C₀)`:
the four edges between the two pairs give `n² wbar = 4 n²` -/
theorem one_hyp (C₀ : ℝ) (n : ℕ) (h4 : 4 ≤ n) (hC : C₀ ≤ n) : let G := one n
    let a : Fin n := ⟨0, by omega⟩; let b : Fin n := ⟨1, by omega⟩; let c : Fin n := ⟨2, by omega⟩; let d : Fin n := ⟨3, by omega⟩
    (∀ i j, G.w i j ≤ 1) ∧ (∀ h2, (1 : ℝ) * Fintype.card (Fin n) ≤ G.lam2 h2) ∧ 0 < G.w a b ∧ 0 < G.w c d ∧ s(a, b) ≠ s(c, d) ∧ ¬ (a = c ∨ a = d ∨ b = c ∨ b = d) ∧
      C₀ ≤ (Fintype.card (Fin n) : ℝ) ^ 2 * (∑ i ∈ {a, b}, ∑ k ∈ {c, d}, G.H s(a, b) s(c, d) i k) +
        ∑ i ∈ {a, b}, ∑ k ∈ {c, d}, ∑ j, G.H s(a, b) s(c, d) i j * G.H s(a, b) s(c, d) j k := by
  intro G a b c d
  have H0 : ∀ i j, 0 ≤ G.H s(a, b) s(c, d) i j := fun i j => by unfold WGraph.H; split_ifs; exacts [le_rfl, G.nonneg i j]
  have ab : a ≠ b := by simp [a, b]
  have cd : c ≠ d := by simp [c, d]
  refine ⟨fun i j => by simp only [G, one]; split_ifs <;> norm_num, one_lam2 n, by simp [G, one, a, b], by simp [G, one, c, d], by simp [a, b, c, d], by simp [a, b, c, d], ?_⟩
  have k0 : 0 ≤ ∑ i ∈ {a, b}, ∑ k ∈ {c, d}, ∑ j, G.H s(a, b) s(c, d) i j * G.H s(a, b) s(c, d) j k :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ => mul_nonneg (H0 i j) (H0 j k)
  have w1 : 1 ≤ ∑ i ∈ {a, b}, ∑ k ∈ {c, d}, G.H s(a, b) s(c, d) i k := by
    have e1 : G.H s(a, b) s(c, d) a c = 1 := by simp [WGraph.H, G, one, a, b, c, d]
    rw [← e1]
    exact (Finset.single_le_sum (f := fun k => G.H s(a, b) s(c, d) a k) (fun k _ => H0 a k) (by simp : c ∈ ({c, d} : Finset (Fin n)))).trans
      (Finset.single_le_sum (f := fun i => ∑ k ∈ ({c, d} : Finset (Fin n)), G.H s(a, b) s(c, d) i k) (fun i _ => Finset.sum_nonneg fun k _ => H0 i k) (by simp : a ∈ ({a, b} : Finset (Fin n))))
  have n4 : (4 : ℝ) ≤ n := by exact_mod_cast h4
  rw [Fintype.card_fin]
  nlinarith [sq_nonneg (n : ℝ)]
end Paper
