import Criterion.Convexity

/-!
# The matrix criterion

`criterion_lt`: at `h_0 < 1` an admissible table has all 64 signs iff its Hermitian matrix is positive semidefinite.
`criterion_one`: the case `h_0 = 1`. `h_le_one`: there is no other case. The file also contains the convexity statement of
`Criterion.Convexity` for `h_i = 1`.
-/

namespace KGW.PS

set_option maxRecDepth 20000

open Filter Topology Complex
open scoped ComplexOrder

attribute [local irreducible] ed0 ed1 ed2 ed3 ed4 ed5 edAll Ph inv7

/-- The Gram matrix with unit diagonal and off-diagonal entries `v 1, v 2, v 3`. -/
def Gr (v : Fin 7 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, (v 3 : ℂ), (v 2 : ℂ); (v 3 : ℂ), 1, (v 1 : ℂ); (v 2 : ℂ), (v 1 : ℂ), 1]

theorem Gr_herm (v : Fin 7 → ℝ) : (Gr v).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Gr, Matrix.conjTranspose_apply]

theorem Gr_det (v : Fin 7 → ℝ) : ((Gr v).det).re
    = 1 - v 1^2 - v 2^2 - v 3^2 + 2 * v 1 * v 2 * v 3 := by
  rw [Matrix.det_fin_three]
  simp [Gr, Complex.mul_re, Complex.mul_im]
  ring

theorem Gr_shr (s : ℝ) (v : Fin 7 → ℝ) : Gr (shr s v)
    = (s:ℂ) • Gr v + ((1 - s : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Gr, shr]

/-- Points with `h_0 = 1`, `c_k = - h_k` and positive definite Gram matrix are limits of points of
the region. -/
theorem closure_one_pd (v : Fin 7 → ℝ) (h0 : v 0 = 1) (c1 : v 4 = -v 1) (c2 : v 5 = -v 2)
    (c3 : v 6 = -v 3) (k3 : v 3^2 < 1)
    (hd : 0 < 1 - v 1^2 - v 2^2 - v 3^2 + 2 * v 1 * v 2 * v 3) : v ∈ closure Reg := by
  let f : ℝ → Fin 7 → ℝ := fun s => ![s, v 1, v 2, v 3, -(s*v 1), -(s*v 2), -(s*v 3)]
  have hc : Continuous f := by
    rw [continuous_pi_iff]; intro i; fin_cases i <;> simp [f] <;> fun_prop
  have f1 : f 1 = v := by
    funext i; fin_cases i <;> simp [f, h0, c1, c2, c3]
  have ht : Tendsto f (𝓝[<] 1) (𝓝 v) := by
    have := hc.tendsto 1
    rw [f1] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hg : ∀ᶠ s : ℝ in 𝓝[<] 1, 0 < 1 - v 1^2 - v 2^2 - v 3^2 + 2 * s * (v 1 * v 2 * v 3) := by
    have c : Continuous (fun s : ℝ => 1 - v 1^2 - v 2^2 - v 3^2 + 2 * s * (v 1 * v 2 * v 3)) := by
      fun_prop
    have h1 := c.tendsto 1
    have h2 : 0 < 1 - v 1^2 - v 2^2 - v 3^2 + 2 * (1:ℝ) * (v 1 * v 2 * v 3) := by linarith
    exact (h1.mono_left nhdsWithin_le_nhds).eventually_const_lt h2
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num), hg] with s hs hG
  obtain ⟨s0, s1⟩ := hs
  have p2 : s^2 < 1 := by nlinarith
  have hg1 : 0 < 1 - s^2 := by linarith
  refine reg_of_chain _ p2 ?_ ?_
  · have e : Mm (f s 0) (f s 3) (f s 6) = (1 - s^2) * (1 - v 3^2) := by
      change Mm s (v 3) (-(s*v 3)) = _
      simp only [Mm]; ring
    rw [e]; exact mul_pos hg1 (by linarith)
  · have e : Omv (f s) = (1 - s^2) * (1 - v 1^2 - v 2^2 - v 3^2 + 2 * s * (v 1 * v 2 * v 3)) := by
      change Omh s (v 1) (v 2) (v 3) (-(s*v 1)) (-(s*v 2)) (-(s*v 3)) = _
      simp only [Omh]; ring
    rw [e]; exact mul_pos hg1 hG

/-- At `h_0 = 1` the closed region is: `c_k = - h_k` and the Gram matrix is positive semidefinite. -/
theorem closure_one (v : Fin 7 → ℝ) (h0 : v 0 = 1) : v ∈ closure Reg ↔
    (v 4 = -v 1 ∧ v 5 = -v 2 ∧ v 6 = -v 3 ∧ (Gr v).PosSemidef) := by
  constructor
  · intro hv
    obtain ⟨_, k1, k2, k3, m01, _, m02, _, m03, m12, _⟩ := closure_Reg_subset hv
    have sq : ∀ x c : ℝ, 0 ≤ Mm 1 x c → c = -x := by
      intro x c h
      have e : Mm 1 x c = -(c + x)^2 := by simp only [Mm]; ring
      rw [e] at h
      have h2 : (c + x)^2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      have h3 := pow_eq_zero_iff (two_ne_zero) |>.1 h2
      linarith
    rw [h0] at m01 m02 m03
    have c1 := sq _ _ m01
    have c2 := sq _ _ m02
    have c3 := sq _ _ m03
    refine ⟨c1, c2, c3, ?_⟩
    refine posSemidef_of_minors_nonneg (Gr_herm v) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp [Gr]
    · simp [Gr]
    · simp [Gr]
    · simp [Gr, Complex.mul_re, Complex.mul_im]; nlinarith [k3]
    · simp [Gr, Complex.mul_re, Complex.mul_im]; nlinarith [k2]
    · simp [Gr, Complex.mul_re, Complex.mul_im]; nlinarith [k1]
    · rw [Gr_det]
      rw [c3] at m12
      simp only [Mm] at m12
      linarith
  · rintro ⟨c1, c2, c3, hG⟩
    have key : ∀ s : ℝ, 0 < s → s < 1 → shr s v ∈ closure Reg := by
      intro s s0 s1
      have hpd : (Gr (shr s v)).PosDef := by
        rw [Gr_shr]
        have a1 : ((s:ℂ) • Gr v).PosSemidef := hG.smul (by exact_mod_cast s0.le)
        have a2 : (((1 - s : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)).PosDef := by
          refine Matrix.PosDef.one.smul ?_
          have : 0 < 1 - s := by linarith
          exact_mod_cast this
        exact Matrix.PosDef.posSemidef_add a1 a2
      obtain ⟨_, b2, b3⟩ := (posDef_iff_leading_minors_pos (Gr_herm _)).1 hpd
      rw [Gr_det] at b3
      have b2' : (shr s v 3)^2 < 1 := by
        have e : (Gr (shr s v) 0 0 * Gr (shr s v) 1 1 - Gr (shr s v) 0 1 * Gr (shr s v) 1 0).re
            = 1 - (shr s v 3)^2 := by
          simp [Gr, Complex.mul_re, Complex.mul_im]; ring
        rw [e] at b2; linarith
      refine closure_one_pd _ h0 ?_ ?_ ?_ b2' b3
      · change s * v 4 = -(s * v 1); rw [c1]; ring
      · change s * v 5 = -(s * v 2); rw [c2]; ring
      · change s * v 6 = -(s * v 3); rw [c3]; ring
    have hc : Continuous (fun s : ℝ => shr s v) := by
      rw [continuous_pi_iff]; intro i; fin_cases i <;> simp [shr] <;> fun_prop
    have h1 : shr 1 v = v := by
      funext i; fin_cases i <;> simp [shr]
    have ht : Tendsto (fun s : ℝ => shr s v) (𝓝[<] 1) (𝓝 v) := by
      have := hc.tendsto 1
      rw [h1] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine isClosed_closure.mem_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with s hs
    exact key s hs.1 hs.2

theorem Gr_sum {ι : Type*} [Fintype ι] (lam : ι → ℝ) (h1 : ∑ a, lam a = 1)
    (u : ι → Fin 7 → ℝ) : Gr (∑ a, lam a • u a) = ∑ a, ((lam a : ℝ) : ℂ) • Gr (u a) := by
  have h1' : (∑ a, ((lam a : ℝ) : ℂ)) = 1 := by exact_mod_cast h1
  ext i j
  rw [Matrix.sum_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Gr, Finset.sum_apply, h1']

/-- Convexity of the closed region at `h_0 = 1`. -/
theorem convex1 {ι : Type*} [Fintype ι] (lam : ι → ℝ) (h0 : ∀ a, 0 ≤ lam a)
    (h1 : ∑ a, lam a = 1) (u : ι → Fin 7 → ℝ) (hu : ∀ a, u a 0 = 1) (hc : ∀ a, u a ∈ closure Reg) :
    ∑ a, lam a • u a ∈ closure Reg := by
  have hs : ∀ j, (∑ a, lam a • u a) j = ∑ a, lam a * u a j := by
    intro j; simp [Finset.sum_apply]
  have hh := fun a => (closure_one (u a) (hu a)).1 (hc a)
  have hz : (∑ a, lam a • u a) 0 = 1 := by rw [hs]; simp only [hu, mul_one]; exact h1
  refine (closure_one _ hz).2 ⟨?_, ?_, ?_, ?_⟩
  · rw [hs, hs, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [(hh a).1]; ring
  · rw [hs, hs, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [(hh a).2.1]; ring
  · rw [hs, hs, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [(hh a).2.2.1]; ring
  · rw [Gr_sum lam h1 u]
    refine Matrix.posSemidef_sum _ fun a _ => ?_
    exact (hh a).2.2.2.smul (by exact_mod_cast h0 a)

/-- **Convexity for `h_i ≤ 1`.** -/
theorem convexity_le_one {ι : Type*} [Fintype ι] (i : Fin 4) (T : Table ℝ) (Ta : ι → Table ℝ)
    (hT : Admissible T) (hTa : ∀ a, Admissible (Ta a))
    (hi : ∀ a, inv7 (Ta a) (hpos i) = inv7 T (hpos i)) (hle : inv7 T (hpos i) ≤ 1)
    (hgood : ∀ a, AllSigns (Ta a)) (lam : ι → ℝ) (h0 : ∀ a, 0 ≤ lam a) (h1 : ∑ a, lam a = 1)
    (hconv : inv7 T = ∑ a, lam a • inv7 (Ta a)) : AllSigns T := by
  rcases hle.lt_or_eq with h | h
  · exact convexity i T Ta hT hTa hi h hgood lam h0 h1 hconv
  · rw [allSigns_iff_closure T hT.nn hT.pos]
    have hc := convex1 lam h0 h1 (fun a => kl i (inv7 (Ta a)))
      (fun a => by rw [kl_zero, hi a]; exact h)
      (fun a => kl_closure i _ ((allSigns_iff_closure _ (hTa a).nn (hTa a).pos).1 (hgood a)))
    rw [← kl_sum, ← hconv] at hc
    have := kl_closure i _ hc
    rwa [kl_kl] at this

/-- A table with all 64 signs has every `h_i ≤ 1`. -/
theorem h_le_one (i : Fin 4) (T : Table ℝ) (hT : Admissible T) (hg : AllSigns T) :
    inv7 T (hpos i) ≤ 1 := by
  obtain ⟨k0, k1, k2, k3, _⟩ := closure_Reg_subset ((allSigns_iff_closure T hT.nn hT.pos).1 hg)
  have hs : (inv7 T (hpos i))^2 ≤ 1 := by
    fin_cases i
    · exact k0
    · exact k1
    · exact k2
    · exact k3
  exact (abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith))).2

/-- **Convexity without a condition on the common value**: `h_i ≤ 1` is automatic,
because the `T_a` have all 64 signs. -/
theorem convexity_all {ι : Type*} [Fintype ι] (i : Fin 4) (T : Table ℝ) (Ta : ι → Table ℝ)
    (hT : Admissible T) (hTa : ∀ a, Admissible (Ta a))
    (hi : ∀ a, inv7 (Ta a) (hpos i) = inv7 T (hpos i)) (hgood : ∀ a, AllSigns (Ta a))
    (lam : ι → ℝ) (h0 : ∀ a, 0 ≤ lam a) (h1 : ∑ a, lam a = 1)
    (hconv : inv7 T = ∑ a, lam a • inv7 (Ta a)) : AllSigns T := by
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at h1
  obtain ⟨a⟩ := hne
  exact convexity_le_one i T Ta hT hTa hi (by rw [← hi a]; exact h_le_one i _ (hTa a) (hgood a))
    hgood lam h0 h1 hconv

/-- **Matrix criterion at `h_0 < 1`**, after division by the pair marginals. -/
theorem criterion_lt (T : Table ℝ) (hT : Admissible T) (h : (inv7 T 0)^2 < 1) :
    AllSigns T ↔ (Mx (inv7 T 0) (inv7 T)).PosSemidef := by
  rw [allSigns_iff_closure T hT.nn hT.pos]
  exact ⟨psd_of_closure _ h _ rfl, closure_of_psd _ h _ rfl⟩

/-- **Matrix criterion at `h_0 = 1`.** (`h_le_one`: for `h_0 > 1` the signs never all hold.) -/
theorem criterion_one (T : Table ℝ) (hT : Admissible T) (h : inv7 T 0 = 1) :
    AllSigns T ↔ (inv7 T 4 = -inv7 T 1 ∧ inv7 T 5 = -inv7 T 2 ∧ inv7 T 6 = -inv7 T 3 ∧
      (Gr (inv7 T)).PosSemidef) := by
  rw [allSigns_iff_closure T hT.nn hT.pos]
  exact closure_one _ h

end KGW.PS
