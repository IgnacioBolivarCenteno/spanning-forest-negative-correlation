import ThreeVertices.CubeStatements

/-! # Analytic and polynomial tools for the curve of step 16 of `README.md` -/

open Asymptotics Filter Topology

namespace Three.CurveAux

/-- If `p = O(|y|^n)` near `q`, then along the curve `x = 1/2 + c a` one gets the order of `64 T^3 p(x)`. No
differentiability of the square root is needed: `x (1 - x)` is rational, and `x ≤ 1/2` picks the root. -/
theorem curve_core {l : Filter ℝ} (p : (Fin 3 → ℝ) → ℝ) (q : Fin 3 → ℝ) (hq : ∀ i, q i ≤ 0) (n : ℕ)
    (hp : ∃ K : ℝ, ∀ y : Fin 3 → ℝ, (∀ k, |y k| ≤ 1) → |p (q + y)| ≤ K * (∑ k, |y k|) ^ n)
    (T : ℝ → ℝ) (a : Fin 3 → ℝ → ℝ) (h : ℝ → ℝ) (h0 : Tendsto h l (𝓝 0)) (κ : ℝ) (hκ : κ ^ 2 = 1)
    (hT : ∀ᶠ s in l, 0 < T s) (ha : ∀ i, ∀ᶠ s in l, κ * a i s ≤ 0)
    (hw : ∀ i, (fun s => 1 / 4 - a i s ^ 2 / (4 * T s) - q i * (1 - q i)) =O[l] h) (G : ℝ → ℝ)
    (hG : ∀ s c, 0 < T s → c ^ 2 * (4 * T s) = 1 → 64 * T s ^ 3 * p (fun i => 1 / 2 + c * a i s) = G s) :
    G =O[l] fun s => T s ^ 3 * h s ^ n := by
  let c : ℝ → ℝ := fun s => κ * (2 * √(T s))⁻¹
  have hc : ∀ s, 0 < T s → c s ^ 2 * (4 * T s) = 1 := by
    intro s hs
    have h1 : √(T s) ^ 2 = T s := Real.sq_sqrt hs.le
    have h2 : √(T s) ≠ 0 := (Real.sqrt_pos.2 hs).ne'
    simp only [c]
    rw [mul_pow, hκ, inv_pow, mul_pow, h1]
    field_simp; ring
  let z : Fin 3 → ℝ → ℝ := fun i s => 1 / 2 + c s * a i s - q i
  have hz : ∀ i, z i =O[l] h := by
    intro i
    refine IsBigO.trans ?_ (hw i)
    refine IsBigO.of_bound 2 ?_
    filter_upwards [hT, ha i] with s hs hs2
    have h1 : c s * a i s ≤ 0 := by
      have : 0 < (2 * √(T s))⁻¹ := inv_pos.2 (mul_pos two_pos (Real.sqrt_pos.2 hs))
      have e : c s * a i s = (2 * √(T s))⁻¹ * (κ * a i s) := by simp only [c]; ring
      rw [e]; exact mul_nonpos_of_nonneg_of_nonpos this.le hs2
    have h2 : a i s ^ 2 / (4 * T s) = (c s * a i s) ^ 2 := by
      have h4 : (4 * T s) ≠ 0 := by positivity
      rw [div_eq_iff h4]; linear_combination (-(a i s) ^ 2) * hc s hs
    have h3 : 1 / 4 - a i s ^ 2 / (4 * T s) - q i * (1 - q i) = z i s * (1 / 2 - c s * a i s - q i) := by
      rw [h2]; simp only [z]; ring
    rw [h3, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    have h5 : 1 / 2 ≤ |1 / 2 - c s * a i s - q i| := le_trans (by linarith [hq i]) (le_abs_self _)
    nlinarith [abs_nonneg (z i s)]
  obtain ⟨K, hK⟩ := hp
  have hS : (fun s => (∑ k, |z k s|) ^ n) =O[l] fun s => h s ^ n :=
    (IsBigO.fun_sum fun k _ => (hz k).abs_left).pow n
  have hz1 : ∀ᶠ s in l, ∀ k, |z k s| ≤ 1 := by
    rw [eventually_all]; intro k
    have h1 := (hz k).trans_tendsto h0
    have h2 := (h1.abs).eventually (gt_mem_nhds (show |(0:ℝ)| < 1 by norm_num))
    filter_upwards [h2] with s hs using hs.le
  have hP : (fun s => p (fun i => 1 / 2 + c s * a i s)) =O[l] fun s => h s ^ n := by
    refine IsBigO.trans ?_ hS
    refine IsBigO.of_bound K ?_
    filter_upwards [hz1] with s hs
    have h1 := hK (fun k => z k s) hs
    have e : (q + fun k => z k s) = fun i => 1 / 2 + c s * a i s := by
      funext i; simp only [Pi.add_apply, z]; ring
    rw [e] at h1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (∑ k, |z k s|) ^ n)]
    exact h1
  have h1 : G =ᶠ[l] fun s => 64 * (T s ^ 3 * p (fun i => 1 / 2 + c s * a i s)) := by
    filter_upwards [hT] with s hs
    rw [← hG s (c s) hs (hc s hs)]; ring
  exact h1.trans_isBigO (((isBigO_refl _ _).mul hP).const_mul_left 64)

open Polynomial in
/-- A real polynomial that is `O((s - s₀)²)` near `s₀` is divisible by `(s - s₀)²`. -/
theorem dvd_of_isBigO_sq (G : ℝ[X]) (s0 : ℝ) (h : (fun s => G.eval s) =O[𝓝 s0] fun s => (s - s0) ^ 2) :
    (X - C s0) ^ 2 ∣ G := by
  have h0 : G.eval s0 = 0 := by
    have := h.eq_zero_imp.self_of_nhds
    exact this (by simp)
  obtain ⟨H, rfl⟩ := dvd_iff_isRoot.2 h0
  obtain ⟨c, hc⟩ := h.bound
  have h1 : ∀ᶠ s in 𝓝[≠] s0, |H.eval s| ≤ c * |s - s0| := by
    filter_upwards [hc.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hne
    have hpos : 0 < |s - s0| := abs_pos.2 (sub_ne_zero.2 hne)
    simp only [eval_mul, eval_sub, eval_X, eval_C, Real.norm_eq_abs, abs_mul, abs_pow] at hs
    nlinarith
  have h2 : Tendsto (fun s => |H.eval s|) (𝓝[≠] s0) (𝓝 |H.eval s0|) :=
    ((H.continuous.abs).tendsto s0).mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun s => c * |s - s0|) (𝓝[≠] s0) (𝓝 (c * |s0 - s0|)) :=
    (Continuous.tendsto (by fun_prop) s0).mono_left nhdsWithin_le_nhds
  have h4 := le_of_tendsto_of_tendsto h2 h3 h1
  have h5 : H.eval s0 = 0 := by simpa using h4
  obtain ⟨H', rfl⟩ := dvd_iff_isRoot.2 h5
  exact ⟨H', by ring⟩

open Polynomial in
theorem natDegree_le_of_growth (G : ℝ[X]) (n : ℕ) (h : (fun s => G.eval s) =O[atTop] fun s => s ^ n) :
    G.natDegree ≤ n := by
  by_contra hlt
  push Not at hlt
  have hd : (X ^ n : ℝ[X]).degree < G.degree := by
    rw [degree_X_pow, degree_eq_natDegree (by rintro rfl; simp at hlt)]; exact_mod_cast hlt
  have h1 : (fun s : ℝ => (X ^ n : ℝ[X]).eval s) =o[atTop] fun s => G.eval s :=
    isLittleO_atTop_of_degree_lt _ _ hd
  have h2 := h1.trans_isBigO h
  simp only [eval_pow, eval_X] at h2
  obtain ⟨s, hs1, hs2⟩ := ((h2.bound (show (0:ℝ) < 1 / 2 by norm_num)).and (eventually_gt_atTop 0)).exists
  have hpos : 0 < s ^ n := by positivity
  rw [Real.norm_eq_abs, abs_of_pos hpos] at hs1
  linarith

open Polynomial in
/-- The division: three different double roots, and degree at most 9. -/
theorem exists_cubic (G : ℝ[X]) (y η : Fin 3 → ℝ) (hη : ∀ i, η i ≠ 0)
    (hd : ∀ i j, i ≠ j → y i * η j ≠ y j * η i)
    (h : ∀ i, (X - C (-(y i / η i))) ^ 2 ∣ G) (h9 : G.natDegree ≤ 9) :
    ∃ Q : ℝ[X], Q.natDegree ≤ 3 ∧
      ∀ s, G.eval s = ((y 0 + s * η 0) * (y 1 + s * η 1) * (y 2 + s * η 2)) ^ 2 * Q.eval s := by
  have hprod : ∏ i, (X - C (-(y i / η i))) ^ 2 ∣ G := by
    refine Finset.prod_dvd_of_coprime ?_ fun i _ => h i
    intro i _ j _ hij
    refine IsCoprime.pow (isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 _ ?_))
    intro h0
    apply hd i j hij
    have h1 := hη i; have h2 := hη j
    have h3 : y i / η i = y j / η j := by linarith
    rwa [div_eq_div_iff h1 h2] at h3
  obtain ⟨Q, hQ⟩ := hprod
  let k := (η 0 * η 1 * η 2) ^ 2
  have hk : k ≠ 0 := pow_ne_zero _ (mul_ne_zero (mul_ne_zero (hη 0) (hη 1)) (hη 2))
  refine ⟨C k⁻¹ * Q, ?_, fun s => ?_⟩
  · refine (natDegree_C_mul_le _ _).trans ?_
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    have hm : (∏ i, (X - C (-(y i / η i))) ^ 2).Monic := monic_prod_of_monic _ _ fun i _ => (monic_X_sub_C _).pow 2
    have hdeg : (∏ i, (X - C (-(y i / η i))) ^ 2).natDegree = 6 := by
      rw [natDegree_prod_of_monic _ _ fun i _ => (monic_X_sub_C _).pow 2]
      simp [natDegree_pow]
    rw [hQ, hm.natDegree_mul' hQ0, hdeg] at h9
    omega
  · rw [hQ]
    have h0 := hη 0; have h1 := hη 1; have h2 := hη 2
    simp only [Fin.prod_univ_three, eval_mul, eval_pow, eval_sub, eval_X, eval_C, k]
    field_simp
    ring

end Three.CurveAux
