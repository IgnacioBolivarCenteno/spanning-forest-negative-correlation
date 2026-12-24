import Criterion.Necessity

/-! # The positive semidefinite matrix, and convexity at one common number `h_i < 1` -/

namespace KGW.PS

set_option maxRecDepth 20000

open Filter Topology Complex
open scoped ComplexOrder

attribute [local irreducible] ed0 ed1 ed2 ed3 ed4 ed5 edAll Ph inv7

/-- Admissible tables: nonnegative entries, positive discrete weight, and all
six pair marginals positive. -/
def Admissible (T : Table ℝ) : Prop :=
  (∀ i, 0 ≤ T i) ∧ 0 < T 14 ∧ 0 < P01 T ∧ 0 < P02 T ∧ 0 < P03 T ∧ 0 < P12 T ∧ 0 < P13 T ∧ 0 < P23 T

theorem Admissible.nn {T : Table ℝ} (h : Admissible T) : Nn T := ⟨h.1, h.2.1⟩

theorem Admissible.pos {T : Table ℝ} (h : Admissible T) : Pos T := ⟨Zt_pos h.nn, h.2.2⟩

/-- Two admissible tables with the same seven numbers
`(h_0, h_1, h_2, h_3, c_1, c_2, c_3)` both have all 64 signs, or both do not. -/
theorem pair_scaling (T T' : Table ℝ) (hT : Admissible T) (hT' : Admissible T')
    (hv : inv7 T = inv7 T') : AllSigns T ↔ AllSigns T' := by
  rw [allSigns_iff_closure T hT.nn hT.pos, allSigns_iff_closure T' hT'.nn hT'.pos, hv]

/-! ### The matrix at the terminal `0` -/

/-- The Hermitian matrix with diagonal `sqrt (1 - x^2)` and off-diagonal entries built from
`c_k + (x + i sqrt (1 - x^2)) h_k`. -/
noncomputable def Mx (x : ℝ) (v : Fin 7 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Dmat ![1, 1, 1] ![v 1, v 2, v 3] ![v 4, v 5, v 6] (Real.sqrt (1 - x^2)) x

theorem gh (x : ℝ) (hx : x^2 < 1) : (Real.sqrt (1 - x^2))^2 + x^2 = 1 := by
  rw [Real.sq_sqrt (by linarith)]; ring

theorem Mx_herm (x : ℝ) (v : Fin 7 → ℝ) : (Mx x v).IsHermitian := Dmat_isHermitian _ _ _ _ _

theorem Mx_det (x : ℝ) (hx : x^2 < 1) (v : Fin 7 → ℝ) (h0 : v 0 = x) :
    ((Mx x v).det).re = Real.sqrt (1 - x^2) * Omv v := by
  rw [Mx, det_Dmat _ _ _ _ _ (gh x hx), Complex.ofReal_re]
  congr 1
  simp only [omegaForm, Omv, Omh, h0, Matrix.cons_val]
  ring

theorem Mx_diag (x : ℝ) (v : Fin 7 → ℝ) (i : Fin 3) : (Mx x v i i).re = Real.sqrt (1 - x^2) := by
  fin_cases i <;> simp [Mx, Dmat]

theorem Mx_m12 (x : ℝ) (hx : x^2 < 1) (v : Fin 7 → ℝ) (h0 : v 0 = x) :
    (Mx x v 1 1 * Mx x v 2 2 - Mx x v 1 2 * Mx x v 2 1).re = Mm (v 0) (v 1) (v 4) := by
  rw [Mx, minor_Dmat_12 _ _ _ _ _ (gh x hx), Complex.ofReal_re]
  simp only [Mm, h0, Matrix.cons_val]; ring

theorem Mx_m02 (x : ℝ) (hx : x^2 < 1) (v : Fin 7 → ℝ) (h0 : v 0 = x) :
    (Mx x v 0 0 * Mx x v 2 2 - Mx x v 0 2 * Mx x v 2 0).re = Mm (v 0) (v 2) (v 5) := by
  rw [Mx, minor_Dmat_02 _ _ _ _ _ (gh x hx), Complex.ofReal_re]
  simp only [Mm, h0, Matrix.cons_val]; ring

theorem Mx_m01 (x : ℝ) (hx : x^2 < 1) (v : Fin 7 → ℝ) (h0 : v 0 = x) :
    (Mx x v 0 0 * Mx x v 1 1 - Mx x v 0 1 * Mx x v 1 0).re = Mm (v 0) (v 3) (v 6) := by
  rw [Mx, minor_Dmat_01 _ _ _ _ _ (gh x hx), Complex.ofReal_re]
  simp only [Mm, h0, Matrix.cons_val]; ring

/-- Points of the closed region with `h_0 = x`, `x^2 < 1`, have a positive semidefinite matrix. -/
theorem psd_of_closure (x : ℝ) (hx : x^2 < 1) (v : Fin 7 → ℝ) (h0 : v 0 = x)
    (hv : v ∈ closure Reg) : (Mx x v).PosSemidef := by
  have hc := closure_Reg_subset hv
  obtain ⟨_, _, _, _, m01, _, m02, _, m03, _, hO⟩ := hc
  have hg : 0 ≤ Real.sqrt (1 - x^2) := Real.sqrt_nonneg _
  refine posSemidef_of_minors_nonneg (Mx_herm x v) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [Mx_diag]; exact hg
  · rw [Mx_diag]; exact hg
  · rw [Mx_diag]; exact hg
  · rw [Mx_m01 x hx v h0]; exact m03
  · rw [Mx_m02 x hx v h0]; exact m02
  · rw [Mx_m12 x hx v h0]; exact m01
  · rw [Mx_det x hx v h0]; exact mul_nonneg hg hO

/-- Shrinking of the last six numbers. -/
def shr (s : ℝ) (v : Fin 7 → ℝ) : Fin 7 → ℝ := ![v 0, s*v 1, s*v 2, s*v 3, s*v 4, s*v 5, s*v 6]

theorem Mx_shr (x s : ℝ) (v : Fin 7 → ℝ) : Mx x (shr s v)
    = (s:ℂ) • Mx x v + (((1 - s) * Real.sqrt (1 - x^2) : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [Mx, shr, Dmat, zc, Complex.mul_re, Complex.mul_im] <;> ring

/-- Conversely, a positive semidefinite matrix gives a point of the closed region. -/
theorem closure_of_psd (x : ℝ) (hx : x^2 < 1) (v : Fin 7 → ℝ) (h0 : v 0 = x)
    (hD : (Mx x v).PosSemidef) : v ∈ closure Reg := by
  have hg : 0 < Real.sqrt (1 - x^2) := Real.sqrt_pos.2 (by linarith)
  have key : ∀ s : ℝ, 0 < s → s < 1 → shr s v ∈ Reg := by
    intro s hs hs1
    have h0' : shr s v 0 = x := h0
    have hpd : (Mx x (shr s v)).PosDef := by
      rw [Mx_shr]
      have a1 : ((s:ℂ) • Mx x v).PosSemidef := hD.smul (by exact_mod_cast hs.le)
      have a2 : ((((1 - s) * Real.sqrt (1 - x^2) : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)).PosDef := by
        refine Matrix.PosDef.one.smul ?_
        have : 0 < (1 - s) * Real.sqrt (1 - x^2) := mul_pos (by linarith) hg
        exact_mod_cast this
      exact Matrix.PosDef.posSemidef_add a1 a2
    obtain ⟨_, b2, b3⟩ := (posDef_iff_leading_minors_pos (Mx_herm x _)).1 hpd
    rw [Mx_m01 x hx _ h0'] at b2
    rw [Mx_det x hx _ h0'] at b3
    refine reg_of_chain _ (by rw [h0']; exact hx) b2 ?_
    exact (pos_iff_pos_of_mul_pos b3).1 hg
  have hc : Continuous (fun s : ℝ => shr s v) := by
    rw [continuous_pi_iff]; intro i; fin_cases i <;> simp [shr] <;> fun_prop
  have h1 : shr 1 v = v := by
    funext i; fin_cases i <;> simp [shr]
  have ht : Tendsto (fun s : ℝ => shr s v) (𝓝[<] 1) (𝓝 v) := by
    have := hc.tendsto 1
    rw [h1] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with s hs
  exact key s hs.1 hs.2

theorem Mx_sum {ι : Type*} [Fintype ι] (x : ℝ) (lam : ι → ℝ) (h1 : ∑ a, lam a = 1)
    (u : ι → Fin 7 → ℝ) : Mx x (∑ a, lam a • u a) = ∑ a, ((lam a : ℝ) : ℂ) • Mx x (u a) := by
  have e : ∀ j, (∑ a, lam a • u a) j = ∑ a, lam a * u a j := by
    intro j; simp [Finset.sum_apply]
  have h1' : Real.sqrt (1 - x^2) = ∑ a, lam a * Real.sqrt (1 - x^2) := by
    rw [← Finset.sum_mul, h1, one_mul]
  have aux : ∀ (a b c : ℂ) (j k : Fin 7), a * ((Real.sqrt (1 - x^2) : ℝ) : ℂ)
      + b * (((∑ a, lam a • u a) j : ℝ) : ℂ) + c * (((∑ a, lam a • u a) k : ℝ) : ℂ)
      = ∑ t, ((lam t : ℝ) : ℂ) * (a * ((Real.sqrt (1 - x^2) : ℝ) : ℂ) + b * ((u t j : ℝ) : ℂ)
        + c * ((u t k : ℝ) : ℂ)) := by
    intro a b c j k
    simp only [e, mul_add, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · conv_lhs => rw [h1']
        push_cast
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by ring
      · push_cast
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by ring
    · push_cast
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
  have form : ∀ i j : Fin 3, ∃ (a b c : ℂ) (k l : Fin 7), ∀ v : Fin 7 → ℝ,
      Mx x v i j = a * ((Real.sqrt (1 - x^2) : ℝ) : ℂ) + b * ((v k : ℝ) : ℂ) + c * ((v l : ℝ) : ℂ) := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨1, 0, 0, 0, 0, fun v => by simp [Mx, Dmat]⟩
    · exact ⟨0, 1, ⟨x, Real.sqrt (1 - x^2)⟩, 6, 3, fun v => by
        apply Complex.ext <;> simp [Mx, Dmat, zc]⟩
    · exact ⟨0, 1, ⟨x, -Real.sqrt (1 - x^2)⟩, 5, 2, fun v => by
        apply Complex.ext <;> simp [Mx, Dmat, zc]⟩
    · exact ⟨0, 1, ⟨x, -Real.sqrt (1 - x^2)⟩, 6, 3, fun v => by
        apply Complex.ext <;> simp [Mx, Dmat, zc]⟩
    · exact ⟨1, 0, 0, 0, 0, fun v => by simp [Mx, Dmat]⟩
    · exact ⟨0, ⟨Real.sqrt (1 - x^2), x⟩, ⟨Real.sqrt (1 - x^2), x⟩ * ⟨x, Real.sqrt (1 - x^2)⟩, 4, 1,
        fun v => by apply Complex.ext <;> simp [Mx, Dmat, zc] <;> ring⟩
    · exact ⟨0, 1, ⟨x, Real.sqrt (1 - x^2)⟩, 5, 2, fun v => by
        apply Complex.ext <;> simp [Mx, Dmat, zc]⟩
    · exact ⟨0, ⟨Real.sqrt (1 - x^2), -x⟩, ⟨Real.sqrt (1 - x^2), -x⟩ * ⟨x, -Real.sqrt (1 - x^2)⟩, 4, 1,
        fun v => by apply Complex.ext <;> simp [Mx, Dmat, zc] <;> ring⟩
    · exact ⟨1, 0, 0, 0, 0, fun v => by simp [Mx, Dmat]⟩
  ext i j
  obtain ⟨a, b, c, k, l, hf⟩ := form i j
  rw [Matrix.sum_apply, hf, aux]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.smul_apply, hf, smul_eq_mul]

/-- Convexity of the closed region at one common value of `h_0`. -/
theorem convex0 {ι : Type*} [Fintype ι] (x : ℝ) (hx : x^2 < 1) (lam : ι → ℝ) (h0 : ∀ a, 0 ≤ lam a)
    (h1 : ∑ a, lam a = 1) (u : ι → Fin 7 → ℝ) (hu : ∀ a, u a 0 = x) (hc : ∀ a, u a ∈ closure Reg) :
    ∑ a, lam a • u a ∈ closure Reg := by
  refine closure_of_psd x hx _ ?_ ?_
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hu]
    rw [← Finset.sum_mul, h1, one_mul]
  · rw [Mx_sum x lam h1 u]
    refine Matrix.posSemidef_sum _ fun a _ => ?_
    exact (psd_of_closure x hx (u a) (hu a) (hc a)).smul (by exact_mod_cast h0 a)

/-! ### The other terminals -/

/-- Relabelling of the terminals by the element of the Klein group that exchanges `0` and `i`: it
permutes the four numbers `h` and fixes the `c_k`. -/
def kl (i : Fin 4) (v : Fin 7 → ℝ) : Fin 7 → ℝ :=
  match i with
  | 0 => v
  | 1 => ![v 1, v 0, v 3, v 2, v 4, v 5, v 6]
  | 2 => ![v 2, v 3, v 0, v 1, v 4, v 5, v 6]
  | 3 => ![v 3, v 2, v 1, v 0, v 4, v 5, v 6]

theorem kl_kl (i : Fin 4) (v : Fin 7 → ℝ) : kl i (kl i v) = v := by
  fin_cases i <;> funext j <;> fin_cases j <;> rfl

theorem kl_reg (i : Fin 4) (v : Fin 7 → ℝ) (hv : v ∈ Reg) : kl i v ∈ Reg := by
  obtain ⟨r0, r1, r2, r3, m01, m23, m02, m13, m03, m12, rO⟩ := (mem_Reg v).1 hv
  rw [mem_Reg]
  fin_cases i
  · exact ⟨r0, r1, r2, r3, m01, m23, m02, m13, m03, m12, rO⟩
  · refine ⟨r1, r0, r3, r2, ?_, ?_, m13, m02, m12, m03, ?_⟩
    · rw [Mm_symm]; exact m01
    · rw [Mm_symm]; exact m23
    · refine lt_of_lt_of_eq rO ?_
      change Omh (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
        = Omh (v 1) (v 0) (v 3) (v 2) (v 4) (v 5) (v 6)
      simp only [Omh]; ring
  · refine ⟨r2, r3, r0, r1, m23, m01, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Mm_symm]; exact m02
    · rw [Mm_symm]; exact m13
    · rw [Mm_symm]; exact m12
    · rw [Mm_symm]; exact m03
    · refine lt_of_lt_of_eq rO ?_
      change Omh (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
        = Omh (v 2) (v 3) (v 0) (v 1) (v 4) (v 5) (v 6)
      simp only [Omh]; ring
  · refine ⟨r3, r2, r1, r0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Mm_symm]; exact m23
    · rw [Mm_symm]; exact m01
    · rw [Mm_symm]; exact m13
    · rw [Mm_symm]; exact m02
    · rw [Mm_symm]; exact m03
    · rw [Mm_symm]; exact m12
    · refine lt_of_lt_of_eq rO ?_
      change Omh (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
        = Omh (v 3) (v 2) (v 1) (v 0) (v 4) (v 5) (v 6)
      simp only [Omh]; ring

theorem continuous_kl (i : Fin 4) : Continuous (kl i) := by
  rw [continuous_pi_iff]
  intro j
  fin_cases i <;> fin_cases j <;> simp [kl] <;> fun_prop

theorem kl_closure (i : Fin 4) (v : Fin 7 → ℝ) (hv : v ∈ closure Reg) : kl i v ∈ closure Reg :=
  map_mem_closure (continuous_kl i) hv fun w hw => kl_reg i w hw

theorem kl_sum {ι : Type*} [Fintype ι] (i : Fin 4) (lam : ι → ℝ) (u : ι → Fin 7 → ℝ) :
    kl i (∑ a, lam a • u a) = ∑ a, lam a • kl i (u a) := by
  funext j
  fin_cases i <;> fin_cases j <;> simp [kl, Finset.sum_apply]

/-- The position of `h_i` among the seven numbers. -/
def hpos (i : Fin 4) : Fin 7 := ⟨i.val, by omega⟩

theorem kl_zero (i : Fin 4) (v : Fin 7 → ℝ) : kl i v 0 = v (hpos i) := by
  fin_cases i <;> rfl

theorem hh_nonneg {Z H a b c : ℝ} (h : 0 ≤ H) : 0 ≤ hh Z H a b c :=
  mul_nonneg h (Real.sqrt_nonneg _)

/-- **Convexity.** Fix a terminal `i`. Let `T` and finitely many `T_a` be admissible, all
with the same number `h_i`, and `h_i < 1`. If every `T_a` has all 64 signs and the seven numbers of
`T` are a convex combination of those of the `T_a`, then `T` has all 64 signs. -/
theorem convexity {ι : Type*} [Fintype ι] (i : Fin 4) (T : Table ℝ) (Ta : ι → Table ℝ)
    (hT : Admissible T) (hTa : ∀ a, Admissible (Ta a))
    (hi : ∀ a, inv7 (Ta a) (hpos i) = inv7 T (hpos i)) (hlt : inv7 T (hpos i) < 1)
    (hgood : ∀ a, AllSigns (Ta a)) (lam : ι → ℝ) (h0 : ∀ a, 0 ≤ lam a) (h1 : ∑ a, lam a = 1)
    (hconv : inv7 T = ∑ a, lam a • inv7 (Ta a)) : AllSigns T := by
  rw [allSigns_iff_closure T hT.nn hT.pos]
  have hn : 0 ≤ inv7 T (hpos i) := by
    have k0 := hT.1 0; have k1 := hT.1 1; have k2 := hT.1 2; have k5 := hT.1 5; have k9 := hT.1 9
    unfold inv7
    fin_cases i
    · exact hh_nonneg (add_nonneg k0 k9)
    · exact hh_nonneg (add_nonneg k0 k5)
    · exact hh_nonneg (add_nonneg k0 k2)
    · exact hh_nonneg (add_nonneg k0 k1)
  have hx : (inv7 T (hpos i))^2 < 1 := by nlinarith
  have hc := convex0 (inv7 T (hpos i)) hx lam h0 h1 (fun a => kl i (inv7 (Ta a)))
    (fun a => by rw [kl_zero]; exact hi a)
    (fun a => kl_closure i _ ((allSigns_iff_closure _ (hTa a).nn (hTa a).pos).1 (hgood a)))
  rw [← kl_sum, ← hconv] at hc
  have := kl_closure i _ hc
  rwa [kl_kl] at this

end KGW.PS
