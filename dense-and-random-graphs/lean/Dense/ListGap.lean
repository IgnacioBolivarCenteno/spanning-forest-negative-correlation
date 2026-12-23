import Dense.Gauge

/-!
# The theorem for lists of edges
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Matrix

namespace Dense
universe u

section
variable {V : Type u} [DecidableEq V] [Fintype V]

/-- The sum over the forests is affine in each of the two marked weights. -/
theorem fs_affine (L : List (Ed V)) (a b c d : V) :
    fs one L st0 = 4 * fs one (⟨a, b, 1⟩ :: ⟨c, d, 1⟩ :: L) st0 - 2 * fs one (⟨a, b, 2⟩ :: ⟨c, d, 1⟩ :: L) st0 -
      2 * fs one (⟨a, b, 1⟩ :: ⟨c, d, 2⟩ :: L) st0 + fs one (⟨a, b, 2⟩ :: ⟨c, d, 2⟩ :: L) st0 := by
  simp only [fs]
  split_ifs <;> ring

/-- The normalised sum is at least 1. -/
theorem one_le_Xi {p : V → ℝ} (hp : ∑ i, p i = 1) (L : List (Ed V)) (hw : ∀ e ∈ L, 0 ≤ e.w) {h : Matrix (Option V) (Option V) ℝ}
    (hh : h * LL p L = 1) (hs : hᵀ = h) {a b c d : V} (hab : a ≠ b) (hcd : c ≠ d) :
    0 < -(LL p L).det ∧ 1 ≤ Xi L p (Gh h a b c d) 2 ∅ := by
  have hdet : h.det * (LL p L).det = 1 := by rw [← det_mul, hh, det_one]
  have h1 := tree_le L univ p hp (fun e _ => ⟨mem_univ _, mem_univ _⟩) hw
  have h2 : pm (LL p L) (up univ) = (LL p L).det := by
    unfold pm; congr 1; ext i j
    have : i ∈ up (univ : Finset V) := by rcases i with _ | i <;> simp [up]
    simp [mk, this]
  rw [h2] at h1
  have hT : 0 < -(LL p L).det := by
    rcases h1.1.lt_or_eq with h3 | h3
    · exact h3
    · have : (LL p L).det = 0 := by linarith
      rw [this, mul_zero] at hdet; exact absurd hdet (by norm_num)
  refine ⟨hT, ?_⟩
  have m : ∀ x y : ℝ, x ≠ 0 → y ≠ 0 → _ := fun x y hx hy => marked_formula hp L hh hs hab hcd hx hy
  have h3 := fs_affine L a b c d
  rw [m 1 1 (by norm_num) (by norm_num), m 2 1 (by norm_num) (by norm_num), m 1 2 (by norm_num) (by norm_num), m 2 2 (by norm_num) (by norm_num)] at h3
  have h4 : fs one L st0 = -(LL p L).det * q0 p L h a b c d := by rw [h3]; ring
  rw [h4, q0_eq] at h1
  by_contra h5
  push Not at h5
  have := mul_lt_mul_of_pos_left h5 hT
  linarith [h1.2]

end

set_option maxHeartbeats 4000000 in
theorem list_gap {δ M : ℝ} (hδ : 0 < δ) (hM : 1 ≤ M) : ∃ (N : ℕ) (C1 : ℝ), 0 ≤ C1 ∧ ∀ {V : Type u} [DecidableEq V] [Fintype V] (L : List (Ed V)) (a b c d : V),
    a ≠ b → c ≠ d → Disjoint ({a, b} : Finset V) {c, d} → (∀ e ∈ L, 0 ≤ e.w) → (∀ i j, wL L i j ≤ M) → (∀ i, wL L i i = 0) →
    N ≤ Fintype.card V → Osc (wL L) (δ * Fintype.card V) →
    C1 ≤ (Fintype.card V : ℝ) ^ 2 * (∑ j ∈ ({a, b} : Finset V), ∑ k ∈ ({c, d} : Finset V), wL L k j) +
      ∑ j ∈ ({a, b} : Finset V), ∑ k ∈ ({c, d} : Finset V), ∑ m, wL L j m * wL L k m →
    ∃ (p : V → ℝ) (h : Matrix (Option V) (Option V) ℝ), (∑ i, p i = 1) ∧ h * LL p L = 1 ∧ hᵀ = h ∧
      0 ≤ qe p L h a b c d * qf p L h a b c d - q0 p L h a b c d * qef p L h a b c d := by
  have hM0 : 0 < M := by linarith
  have dp0 : ∀ P : ℝ, 0 ≤ P → 0 ≤ DP δ M P := fun P hP => by unfold DP; positivity
  set D0 := DP δ M 1 with hD0
  have hD00 : 0 ≤ D0 := dp0 1 zero_le_one
  set r : ℝ := 2 / δ + 4 * D0 with hr
  have hr0 : 0 ≤ r := by positivity
  set X1 : ℝ := 4 * M ^ 2 * D0 * (r + 4 * D0) with hX1
  have hX10 : 0 ≤ X1 := by positivity
  set P1 : ℝ := 1 + 2 * X1 with hP1
  have hP10 : 0 ≤ P1 := by positivity
  set D1 := DP δ M P1 with hD1
  have hD10 : 0 ≤ D1 := dp0 P1 hP10
  set B1 : ℝ := 12 * (1 / δ + D1) + 1 with hB1
  have hB11 : 1 ≤ B1 := by rw [hB1]; have : 0 ≤ 1 / δ := by positivity
                           linarith
  obtain ⟨A0, hA0, N1, hcb⟩ := cb_bound.{u} M P1 B1 hM0.le hP10 hB11
  obtain ⟨ν0, hν0, C0, hC0, hgap⟩ := gap_nonneg.{u} (B := B1) (D := D1) (M := M) (P := P1) (A0 := A0) (W := 2 * D1) (c1 := 1 / (2 * M))
    hB11 hD10 hM0.le hP10 hA0 (by positivity) (by positivity)
  refine ⟨⌈N1⌉₊ + ⌈1 / ν0⌉₊ + ⌈8 * D0 * M⌉₊ + ⌈4 * D1 * M⌉₊ + 1, C0 * (2 * M) ^ 2, by positivity, ?_⟩
  intro V _ _ L a b c d hab hcd hdis hL hwM hdiag hN hov hbig
  have hw : ∀ i j, 0 ≤ wL L i j := wL_nonneg L hL
  have hNr : ((⌈N1⌉₊ : ℝ) + ⌈1 / ν0⌉₊ + ⌈8 * D0 * M⌉₊ + ⌈4 * D1 * M⌉₊ + 1) ≤ Fintype.card V := by exact_mod_cast hN
  have x1 := Nat.le_ceil N1
  have x2 := Nat.le_ceil (1 / ν0)
  have x3 := Nat.le_ceil (8 * D0 * M)
  have x4 := Nat.le_ceil (4 * D1 * M)
  have y1 : (0 : ℝ) ≤ ⌈N1⌉₊ := Nat.cast_nonneg _
  have y2 : (0 : ℝ) ≤ ⌈1 / ν0⌉₊ := Nat.cast_nonneg _
  have y3 : (0 : ℝ) ≤ ⌈8 * D0 * M⌉₊ := Nat.cast_nonneg _
  have y4 : (0 : ℝ) ≤ ⌈4 * D1 * M⌉₊ := Nat.cast_nonneg _
  have hn : 1 ≤ Fintype.card V := by omega
  have hn0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have hν : 0 < nu V := by unfold nu; positivity
  have hnν : (Fintype.card V : ℝ) * nu V = 1 := by unfold nu; exact mul_inv_cancel₀ hn0.ne'
  have conv : ∀ x : ℝ, x ≤ Fintype.card V → x * nu V ≤ 1 := fun x hx => by
    calc _ ≤ (Fintype.card V : ℝ) * nu V := by gcongr
      _ = 1 := hnν
  have s0 := conv (8 * D0 * M) (by linarith)
  have s1 := conv (4 * D1 * M) (by linarith)
  have s2 : nu V ≤ ν0 := by
    have := conv (1 / ν0) (by linarith)
    rwa [one_div, inv_mul_le_iff₀ hν0, mul_one] at this
  have hc : 0 < δ * (Fintype.card V : ℝ) := by positivity
  -- the uniform gauge
  set p0 : V → ℝ := fun _ => nu V with hp0
  have sp0 : ∑ i, p0 i = 1 := by simp only [hp0, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; exact hnν
  have hdet0 : IsUnit (LL p0 L).det := isUnit_iff_ne_zero.2 (LL_det sp0 hw hc hov)
  set h0 := (LL p0 L)⁻¹ with hh0
  have hh0r : LL p0 L * h0 = 1 := Matrix.mul_nonsing_inv _ hdet0
  have hh0l : h0 * LL p0 L = 1 := Matrix.nonsing_inv_mul _ hdet0
  have hs0 : h0ᵀ = h0 := by rw [hh0, Matrix.transpose_nonsing_inv, LL_symm]
  have hsy : ∀ i j, h0 i j = h0 j i := fun i j => (congrFun (congrFun hs0 j) i)
  obtain ⟨g1, g2, g3⟩ := green (P := 1) zero_le_one hn hδ hM sp0 hw hov hdiag hwM (fun i => by rw [hp0, one_mul, abs_of_pos hν]) hh0r
  rw [← hD0] at g1 g2
  set ν := nu V
  have hE : D0 * ν ^ 2 ≤ ν / M / 8 := by
    have : D0 * ν ≤ 1 / M / 8 := by rw [div_div, le_div_iff₀ (by positivity)]; linarith
    calc D0 * ν ^ 2 = (D0 * ν) * ν := by ring
      _ ≤ (1 / M / 8) * ν := by gcongr
      _ = _ := by ring
  set al : V → ℝ := fun j => h0 (some j) (some a) - h0 (some j) (some b) with hal
  set ga : V → ℝ := fun j => h0 (some j) (some c) - h0 (some j) (some d) with hga
  have dj : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
    simp only [Finset.disjoint_left, mem_insert, mem_singleton, not_or, forall_eq_or_imp, forall_eq] at hdis
    exact ⟨hdis.1.1, hdis.1.2, hdis.2.1, hdis.2.2⟩
  obtain ⟨hac, had, hbc, hbd⟩ := dj
  set Re := al a - al b with hRe
  set Rf := ga c - ga d with hRf
  set K := al c - al d with hK
  have hK' : ga a - ga b = K := by
    rw [hK]; simp only [hal, hga]; rw [hsy (some a) (some c), hsy (some a) (some d), hsy (some b) (some c), hsy (some b) (some d)]; ring
  have m0 : 0 < ν / M := by positivity
  have eR : ∀ x y : V, x ≠ y → ν / M ≤ (h0 (some x) (some x) - h0 (some x) (some y)) - (h0 (some y) (some x) - h0 (some y) (some y)) ∧
      (h0 (some x) (some x) - h0 (some x) (some y)) - (h0 (some y) (some x) - h0 (some y) (some y)) ≤ r * ν := by
    intro x y hxy
    have z1 := abs_le.1 (g1 x y hxy); have z2 := abs_le.1 (g1 y x hxy.symm)
    have z3 := g2 x; have z4 := g2 y
    have z5 : D0 * ν ^ 2 ≤ D0 * ν := by
      have : ν ≤ 1 := by unfold ν nu; exact inv_le_one_of_one_le₀ (by exact_mod_cast hn)
      have : ν ^ 2 ≤ ν := by nlinarith
      gcongr
    have z6 : r * ν = 2 * (ν / δ) + 4 * (D0 * ν) := by rw [hr]; ring
    constructor
    · linarith [z1.2, z2.2, z3.1, z4.1]
    · rw [z6]; linarith [z1.1, z2.1, z3.2, z4.2]
  have hRe1 := eR a b hab
  have hRf1 := eR c d hcd
  change ν / M ≤ Re ∧ Re ≤ r * ν at hRe1
  change ν / M ≤ Rf ∧ Rf ≤ r * ν at hRf1
  have small2 : ∀ x y z : V, x ≠ y → x ≠ z → |h0 (some x) (some y) - h0 (some x) (some z)| ≤ 2 * D0 * ν ^ 2 := fun x y z h1 h2 =>
    (abs_sub _ _).trans (by linarith [g1 x y h1, g1 x z h2])
  have alc : |al c| ≤ 2 * D0 * ν ^ 2 := small2 c a b hac.symm hbc.symm
  have ald : |al d| ≤ 2 * D0 * ν ^ 2 := small2 d a b had.symm hbd.symm
  have gaa : |ga a| ≤ 2 * D0 * ν ^ 2 := small2 a c d hac had
  have hKb : |K| ≤ 4 * D0 * ν ^ 2 := (abs_sub _ _).trans (by linarith)
  have hKm : |K| ≤ ν / M / 2 := hKb.trans (by linarith)
  set Δ := Re * Rf - K ^ 2 with hΔ
  have hΔ1 : (ν / M) ^ 2 / 2 ≤ Δ := by
    have k1 : K ^ 2 ≤ (ν / M / 2) ^ 2 := by rw [← sq_abs]; gcongr
    have k2 : (ν / M) * (ν / M) ≤ Re * Rf := mul_le_mul hRe1.1 hRf1.1 m0.le (m0.le.trans hRe1.1)
    have k3 := sq_nonneg (ν / M)
    rw [hΔ]; linarith
  have hΔ0 : 0 < Δ := lt_of_lt_of_le (by positivity) hΔ1
  set X := (al c * Rf - ga a * K) / Δ with hXd
  set Y := (ga a * Re - al c * K) / Δ with hYd
  have eqX : X * Re + Y * K = al c := by rw [hXd, hYd]; field_simp; rw [hΔ]; ring
  have eqY : X * K + Y * Rf = ga a := by rw [hXd, hYd]; field_simp; rw [hΔ]; ring
  have frac : ∀ u v R : ℝ, |u| ≤ 2 * D0 * ν ^ 2 → |v| ≤ 2 * D0 * ν ^ 2 → 0 ≤ R → R ≤ r * ν → |(u * R - v * K) / Δ| ≤ X1 * ν := by
    intro u v R hu hv hR0 hR
    rw [abs_div, abs_of_pos hΔ0, div_le_iff₀ hΔ0]
    have hν1 : ν ≤ 1 := by unfold ν nu; exact inv_le_one_of_one_le₀ (by exact_mod_cast hn)
    calc |u * R - v * K| ≤ |u| * |R| + |v| * |K| := by rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
      _ ≤ (2 * D0 * ν ^ 2) * (r * ν) + (2 * D0 * ν ^ 2) * (4 * D0 * ν ^ 2) := by rw [abs_of_nonneg hR0]; gcongr
      _ = 2 * D0 * ν ^ 3 * (r + 4 * D0 * ν) := by ring
      _ ≤ 2 * D0 * ν ^ 3 * (r + 4 * D0 * 1) := by gcongr
      _ = X1 * ν * ((ν / M) ^ 2 / 2) := by rw [hX1]; field_simp; ring
      _ ≤ _ := by gcongr
  have bX : |X| ≤ X1 * ν := frac _ _ _ alc gaa (m0.le.trans hRf1.1) hRf1.2
  have bY : |Y| ≤ X1 * ν := frac _ _ _ gaa alc (m0.le.trans hRe1.1) hRe1.2
  -- the adapted gauge
  set p : V → ℝ := fun i => ν + X * ((if i = a then 1 else 0) - if i = b then 1 else 0) + Y * ((if i = c then 1 else 0) - if i = d then 1 else 0) with hp
  have test : ∀ z : V → ℝ, ∑ i, p i * z i = (∑ i, ν * z i) + X * (z a - z b) + Y * (z c - z d) := by
    intro z
    have : ∀ i, p i * z i = ν * z i + X * ((if i = a then z i else 0) - if i = b then z i else 0) + Y * ((if i = c then z i else 0) - if i = d then z i else 0) := by
      intro i; simp only [hp]; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum (f := fun i => (if i = a then z i else 0) - if i = b then z i else 0),
      ← Finset.mul_sum (f := fun i => (if i = c then z i else 0) - if i = d then z i else 0), Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    simp
  have sp : ∑ i, p i = 1 := by
    have := test fun _ => 1
    simp only [mul_one, sub_self, mul_zero, add_zero] at this
    rw [this]; exact sp0
  have bp : ∀ i, |p i| ≤ P1 * ν := by
    intro i
    have t1 : |((if i = a then 1 else 0) - if i = b then 1 else 0 : ℝ)| ≤ 1 := by split_ifs <;> norm_num
    have t2 : |((if i = c then 1 else 0) - if i = d then 1 else 0 : ℝ)| ≤ 1 := by split_ifs <;> norm_num
    calc |p i| ≤ |ν| + |X| * |((if i = a then 1 else 0) - if i = b then 1 else 0 : ℝ)| + |Y| * |((if i = c then 1 else 0) - if i = d then 1 else 0 : ℝ)| := by
          simp only [hp]; rw [← abs_mul, ← abs_mul]; exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ ν + (X1 * ν) * 1 + (X1 * ν) * 1 := by rw [abs_of_pos hν]; gcongr
      _ = _ := by rw [hP1]; ring
  have hdet : IsUnit (LL p L).det := isUnit_iff_ne_zero.2 (LL_det sp hw hc hov)
  set h := (LL p L)⁻¹ with hh
  have hhr : LL p L * h = 1 := Matrix.mul_nonsing_inv _ hdet
  have hhl : h * LL p L = 1 := Matrix.nonsing_inv_mul _ hdet
  have hs : hᵀ = h := by rw [hh, Matrix.transpose_nonsing_inv, LL_symm]
  -- the mean of the old potentials vanishes
  have mean : ∀ x y : V, ∑ i, ν * (h0 (some i) (some x) - h0 (some i) (some y)) = 0 := by
    intro x y
    have q : ∀ x : V, ∑ i, ν * h0 (some i) (some x) = 0 := fun x => by
      have := (LL_mulVec p0 L (fun o => h0 o (some x))).2
      have e : (LL p0 L *ᵥ fun o => h0 o (some x)) none = (LL p0 L * h0) none (some x) := rfl
      rw [e, hh0r] at this
      simpa using this.symm
    simp only [mul_sub, Finset.sum_sub_distrib, q, sub_self]
  have c1 : h (some c) (some a) = h (some c) (some b) := by
    refine gauge_col sp hhl hh0r g3 ?_
    have := test al
    simp only [hal] at this
    rw [this, mean]
    have := eqX; simp only [hRe, hK, hal] at this
    linarith
  have c2 : h (some a) (some c) = h (some a) (some d) := by
    refine gauge_col sp hhl hh0r g3 ?_
    have := test ga
    simp only [hga] at this
    rw [this, mean]
    have := eqY; rw [← hK'] at this; simp only [hRf, hga] at this
    linarith
  refine ⟨p, h, sp, hhl, hs, ?_⟩
  obtain ⟨k1, k2, k3⟩ := green hP10 hn hδ hM sp hw hov hdiag hwM bp hhr
  rw [← hD1] at k1 k2
  obtain ⟨j1, j2, j3, j4, j5, j6, j7, j8⟩ := sizes hs hn hδ hM hD10 k1 k2 s1 hab hcd c1 c2
  have habs : ∀ i j, |wL L i j| ≤ M := fun i j => by rw [abs_of_nonneg (hw i j)]; exact hwM i j
  have ctx : Ctx L p (Gh h a b c d) B1 D1 M P1 A0 :=
    ⟨hn, hB11, hD10, hM0.le, hP10, hA0, j1, k1, Gh_symm hs a b c d, habs, bp, hcb L p hn habs (by linarith) bp⟩
  refine hgap p L h a b c d hab hcd hdis ctx hw hdiag (fun i => le_trans (by positivity) (j2 i)) (one_le_Xi sp L hL hhl hs hab hcd).2 j3 j4 j5 j6 j7 j8 ?_ s2
  set c1 : ℝ := 1 / (2 * M) with hc1
  have c10 : 0 < c1 := by positivity
  have c11 : c1 ^ 2 ≤ 1 := by
    have : c1 ≤ 1 := by rw [hc1, div_le_one (by positivity)]; linarith
    exact pow_le_one₀ c10.le this
  set ω := ∑ j ∈ ({a, b} : Finset V), ∑ k ∈ ({c, d} : Finset V), wL L k j with hω
  have ω0 : 0 ≤ ω := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => hw k j
  have h1 : (c1 * ν) ^ 2 * (∑ j ∈ ({a, b} : Finset V), ∑ k ∈ ({c, d} : Finset V), ∑ m, wL L j m * wL L k m) ≤
      ∑ j ∈ ({a, b} : Finset V), ∑ k ∈ ({c, d} : Finset V), ∑ m, wL L j m * wL L k m * Gh h a b c d (.inl m) (.inl m) ^ 2 := by
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun m _ => ?_
    have w1 := hw j m; have w2 := hw k m; have := j2 m
    calc _ = wL L j m * wL L k m * (c1 * ν) ^ 2 := by ring
      _ ≤ _ := by gcongr
  simp only [Finset.sum_add_distrib]
  have h2 : (c1 * ν) ^ 2 * ((Fintype.card V : ℝ) ^ 2 * ω) ≤ ω := by
    calc _ = c1 ^ 2 * ((Fintype.card V : ℝ) * ν) ^ 2 * ω := by ring
      _ = c1 ^ 2 * ω := by rw [hnν]; ring
      _ ≤ _ := mul_le_of_le_one_left ω0 c11
  have h3 := mul_le_mul_of_nonneg_left hbig (sq_nonneg (c1 * ν))
  have h4 : (c1 * ν) ^ 2 * (C0 * (2 * M) ^ 2) = C0 * ν ^ 2 := by rw [hc1]; field_simp
  rw [h4] at h3
  linarith

end Dense
