import ThreeVertices.GoodTables

/-! # Polynomial functions of two variables, even and of degree at most 6 -/

open KGW KGW.PS Finset MvPolynomial

namespace Three.HubAux

/-- `PhiP` over any commutative ring. -/
def PhiPg {R : Type*} [CommRing R] (Z p01 p02 p03 p12 p13 p23 h0 h1 h2 h3 l1 l2 l3 : R) : R :=
  -Z^2*l1*l2*l3 - 16*Z*h0*h1*h2*h3 + 4*Z*h0*h1*l1*p01 + 4*Z*h0*h2*l2*p02 + 4*Z*h0*h3*l3*p03 +
    4*Z*h1*h2*l3*p12 + 4*Z*h1*h3*l2*p13 + 4*Z*h2*h3*l1*p23 - Z*l1^2*p01*p23 - Z*l1*l2*p01*p23 -
    Z*l1*l2*p02*p13 + Z*l1*l2*p03*p12 - Z*l1*l3*p01*p23 + Z*l1*l3*p02*p13 - Z*l1*l3*p03*p12 -
    Z*l2^2*p02*p13 + Z*l2*l3*p01*p23 - Z*l2*l3*p02*p13 - Z*l2*l3*p03*p12 - Z*l3^2*p03*p12 -
    4*h0^2*p01*p02*p03 - 4*h0*h1*p01^2*p23 + 4*h0*h1*p01*p02*p13 + 4*h0*h1*p01*p03*p12 +
    4*h0*h2*p01*p02*p23 - 4*h0*h2*p02^2*p13 + 4*h0*h2*p02*p03*p12 + 4*h0*h3*p01*p03*p23 +
    4*h0*h3*p02*p03*p13 - 4*h0*h3*p03^2*p12 - 4*h1^2*p01*p12*p13 + 4*h1*h2*p01*p12*p23 +
    4*h1*h2*p02*p12*p13 - 4*h1*h2*p03*p12^2 + 4*h1*h3*p01*p13*p23 - 4*h1*h3*p02*p13^2 +
    4*h1*h3*p03*p12*p13 - 4*h2^2*p02*p12*p23 - 4*h2*h3*p01*p23^2 + 4*h2*h3*p02*p13*p23 +
    4*h2*h3*p03*p12*p23 - 4*h3^2*p03*p13*p23 + l1*p01^2*p23^2 - 2*l1*p01*p02*p13*p23 -
    2*l1*p01*p03*p12*p23 + l1*p02^2*p13^2 - 2*l1*p02*p03*p12*p13 + l1*p03^2*p12^2 + l2*p01^2*p23^2 -
    2*l2*p01*p02*p13*p23 - 2*l2*p01*p03*p12*p23 + l2*p02^2*p13^2 - 2*l2*p02*p03*p12*p13 +
    l2*p03^2*p12^2 + l3*p01^2*p23^2 - 2*l3*p01*p02*p13*p23 - 2*l3*p01*p03*p12*p23 + l3*p02^2*p13^2 -
    2*l3*p02*p03*p12*p13 + l3*p03^2*p12^2

theorem Ph_g (T : Tab) : Ph T = PhiPg (T 0 + T 1 + T 2 + T 3 + T 4 + T 5 + T 6 + T 7 + T 8 + T 9 + T 10 + T 11 + T 12 + T 13 + T 14)
    (T 0 + T 1 + T 2 + T 3 + T 4) (T 0 + T 1 + T 5 + T 6 + T 7) (T 0 + T 2 + T 5 + T 8 + T 11)
    (T 0 + T 1 + T 8 + T 9 + T 10) (T 0 + T 2 + T 6 + T 9 + T 12) (T 0 + T 3 + T 5 + T 9 + T 13)
    (T 0 + T 9) (T 0 + T 5) (T 0 + T 2) (T 0 + T 1)
    (T 0 + 2 * T 3 - (T 3 + T 6 + T 8)) (T 0 + 2 * T 6 - (T 3 + T 6 + T 8)) (T 0 + 2 * T 8 - (T 3 + T 6 + T 8)) := by
  rw [Ph, Zt_eq]; rfl

def IsPoly (f : (Fin 2 → ℝ) → ℝ) : Prop := ∃ P : MvPolynomial (Fin 2) ℝ, ∀ x, eval x P = f x

theorem IsPoly.const (c : ℝ) : IsPoly fun _ => c := ⟨C c, fun x => by simp⟩
theorem IsPoly.var (i : Fin 2) : IsPoly fun x => x i := ⟨X i, fun x => by simp⟩
theorem IsPoly.add {f g : (Fin 2 → ℝ) → ℝ} (hf : IsPoly f) (hg : IsPoly g) : IsPoly fun x => f x + g x := by
  obtain ⟨P, hP⟩ := hf; obtain ⟨Q, hQ⟩ := hg; exact ⟨P + Q, fun x => by simp [hP, hQ]⟩
theorem IsPoly.sub {f g : (Fin 2 → ℝ) → ℝ} (hf : IsPoly f) (hg : IsPoly g) : IsPoly fun x => f x - g x := by
  obtain ⟨P, hP⟩ := hf; obtain ⟨Q, hQ⟩ := hg; exact ⟨P - Q, fun x => by simp [hP, hQ]⟩
theorem IsPoly.mul {f g : (Fin 2 → ℝ) → ℝ} (hf : IsPoly f) (hg : IsPoly g) : IsPoly fun x => f x * g x := by
  obtain ⟨P, hP⟩ := hf; obtain ⟨Q, hQ⟩ := hg; exact ⟨P * Q, fun x => by simp [hP, hQ]⟩

theorem IsPoly.ph {T : (Fin 2 → ℝ) → Tab} (h : ∀ k, IsPoly fun x => T x k) : IsPoly fun x => Ph (T x) := by
  choose P hP using h
  refine ⟨PhiPg (P 0 + P 1 + P 2 + P 3 + P 4 + P 5 + P 6 + P 7 + P 8 + P 9 + P 10 + P 11 + P 12 + P 13 + P 14)
    (P 0 + P 1 + P 2 + P 3 + P 4) (P 0 + P 1 + P 5 + P 6 + P 7) (P 0 + P 2 + P 5 + P 8 + P 11)
    (P 0 + P 1 + P 8 + P 9 + P 10) (P 0 + P 2 + P 6 + P 9 + P 12) (P 0 + P 3 + P 5 + P 9 + P 13)
    (P 0 + P 9) (P 0 + P 5) (P 0 + P 2) (P 0 + P 1)
    (P 0 + 2 * P 3 - (P 3 + P 6 + P 8)) (P 0 + 2 * P 6 - (P 3 + P 6 + P 8)) (P 0 + 2 * P 8 - (P 3 + P 6 + P 8)),
    fun x => ?_⟩
  show _ = Ph (T x)
  rw [Ph_g]
  simp only [PhiPg, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, hP]

/-- The homogeneous component of degree `k`, evaluated. -/
theorem hc_eval (P : MvPolynomial (Fin 2) ℝ) (k : ℕ) (v w : ℝ) : eval ![v, w] (homogeneousComponent k P) =
    ∑ i ∈ range (k + 1), P.coeff (Finsupp.single 0 i + Finsupp.single 1 (k - i)) * v ^ i * w ^ (k - i) := by
  have e : homogeneousComponent k P = ∑ i ∈ range (k + 1),
      monomial (Finsupp.single 0 i + Finsupp.single 1 (k - i)) (P.coeff (Finsupp.single 0 i + Finsupp.single 1 (k - i))) := by
    ext d
    rw [coeff_homogeneousComponent, coeff_sum]
    simp only [coeff_monomial]
    have hd : d.degree = d 0 + d 1 := by rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
    have hdd : d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by
      ext i; fin_cases i <;> simp
    split_ifs with h
    · rw [Finset.sum_eq_single (d 0)]
      · have : k - d 0 = d 1 := by omega
        rw [this, ← hdd, ite_eq_left rfl]
      · intro i _ hi
        rw [ite_eq_right]
        intro hc
        apply hi
        rw [← hc]; simp
      · intro hi; exact absurd (Finset.mem_range.2 (by omega)) hi
    · symm; apply Finset.sum_eq_zero
      intro i hi
      rw [ite_eq_right]
      intro hc
      apply h
      have := Finset.mem_range.1 hi
      rw [hd, ← hc]; simp; omega
  rw [e, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp [mul_assoc]

theorem even6 {f : ℝ → ℝ → ℝ} (hp : ∃ P : MvPolynomial (Fin 2) ℝ, ∀ v w, eval ![v, w] P = f v w)
    (h6 : ∀ v w, ∃ c : Fin 7 → ℝ, ∀ n : ℝ, n ≠ 0 → f (n * v) (n * w) = ∑ i, c i * n ^ (6 - (i : ℕ)))
    (hs : ∀ v w, f (-v) (-w) = f v w) :
    ∃ k : ℕ → ℕ → ℝ, ∀ v w, f v w = k 0 0 + (k 2 0 * v ^ 2 + k 1 1 * v * w + k 0 2 * w ^ 2)
      + (k 4 0 * v ^ 4 + k 3 1 * v ^ 3 * w + k 2 2 * v ^ 2 * w ^ 2 + k 1 3 * v * w ^ 3 + k 0 4 * w ^ 4)
      + (k 6 0 * v ^ 6 + k 5 1 * v ^ 5 * w + k 4 2 * v ^ 4 * w ^ 2 + k 3 3 * v ^ 3 * w ^ 3 + k 2 4 * v ^ 2 * w ^ 4
        + k 1 5 * v * w ^ 5 + k 0 6 * w ^ 6) := by
  obtain ⟨P, hP⟩ := hp
  obtain ⟨N, hN⟩ : ∃ N, N = P.totalDegree := ⟨_, rfl⟩
  obtain ⟨G, hGd⟩ : ∃ G : ℝ → ℝ → ℕ → ℝ, ∀ v w k, G v w k = eval ![v, w] (homogeneousComponent k P) :=
    ⟨_, fun _ _ _ => rfl⟩
  have hG0 : ∀ v w k, N < k → G v w k = 0 := by
    intro v w k hk; rw [hGd, homogeneousComponent_eq_zero k P (hN ▸ hk), map_zero]
  have hsum : ∀ v w, f v w = ∑ k ∈ range (N + 1), G v w k := by
    intro v w
    rw [← hP, hN]
    conv_lhs => rw [← sum_homogeneousComponent P]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => (hGd v w k).symm
  have hn : ∀ n v w, f (n * v) (n * w) = ∑ k ∈ range (N + 1), G v w k * n ^ k := by
    intro n v w
    rw [hsum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h := (homogeneousComponent_isHomogeneous k P).eval_smul n ![v, w]
    have e : n • ![v, w] = ![n * v, n * w] := by simp
    rw [e] at h
    rw [hGd, hGd, h, mul_comm]
  have ce : ∀ (a : ℕ → ℝ) (k : ℕ), (∑ j ∈ range (N + 1), Polynomial.C (a j) * Polynomial.X ^ j).coeff k
      = if k < N + 1 then a k else 0 := by
    intro a k
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]; simp only [Finset.mem_range]
  have hbig : ∀ v w k, 6 < k → G v w k = 0 := by
    intro v w k hk
    by_cases hkN : N < k
    · exact hG0 v w k hkN
    obtain ⟨c, hc⟩ := h6 v w
    have hAB : ∑ j ∈ range (N + 1), Polynomial.C (G v w j) * Polynomial.X ^ j
        = ∑ i : Fin 7, Polynomial.C (c i) * Polynomial.X ^ (6 - (i : ℕ)) := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply Set.Infinite.mono (s := ({0}ᶜ : Set ℝ))
      · intro n hn0
        have := hc n hn0
        rw [hn] at this
        simpa [Polynomial.eval_finsetSum] using this
      · exact (Set.finite_singleton (0:ℝ)).infinite_compl
    have h1 := congrArg (fun p : Polynomial ℝ => p.coeff k) hAB
    simp only [ce] at h1
    rw [ite_eq_left (by omega), Polynomial.finsetSum_coeff] at h1
    rw [h1]
    apply Finset.sum_eq_zero
    intro i _
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero]
  have hodd : ∀ v w k, k % 2 = 1 → G v w k = 0 := by
    intro v w k hk
    by_cases hkN : N < k
    · exact hG0 v w k hkN
    have hAB : ∑ j ∈ range (N + 1), Polynomial.C (G v w j) * Polynomial.X ^ j
        = ∑ j ∈ range (N + 1), Polynomial.C ((-1) ^ j * G v w j) * Polynomial.X ^ j := by
      apply Polynomial.funext
      intro n
      have h1 := hs (n * v) (n * w)
      rw [← neg_mul, ← neg_mul, hn, hn] at h1
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [← h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [neg_pow]; ring
    have h1 := congrArg (fun p : Polynomial ℝ => p.coeff k) hAB
    simp only [ce] at h1
    rw [ite_eq_left (by omega), ite_eq_left (by omega), (Nat.odd_iff.2 hk).neg_one_pow] at h1
    linarith
  refine ⟨fun i j => P.coeff (Finsupp.single 0 i + Finsupp.single 1 j), fun v w => ?_⟩
  have h7 : f v w = ∑ k ∈ range 7, G v w k := by
    rw [hsum]
    rcases le_total (N + 1) 7 with h | h
    · apply Finset.sum_subset (Finset.range_mono h)
      intro k _ hk
      exact hG0 v w k (by simpa using hk)
    · symm
      apply Finset.sum_subset (Finset.range_mono h)
      intro k _ hk
      exact hbig v w k (by rw [Finset.mem_range] at hk; omega)
  rw [h7]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [hodd v w 1 rfl, hodd v w 3 rfl, hodd v w 5 rfl]
  simp only [hGd, hc_eval, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  ring

end Three.HubAux
