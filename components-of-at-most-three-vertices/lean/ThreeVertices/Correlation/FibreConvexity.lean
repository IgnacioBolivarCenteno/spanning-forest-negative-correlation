import ThreeVertices.CubeStatements

/-!
# Strict convexity on a fibre (step 12 of `README.md`)

The Hermitian matrix of the criterion, scaled by `sqrt (P_0i P_jk)`, is linear in `T - iso0 T` when the table
`iso0 T` is fixed. This is the strict form of Lemma 5.3.
-/

open KGW KGW.PS Finset Matrix
open scoped ComplexOrder

namespace Three.CorrelationAux

set_option maxRecDepth 20000

/-- Congruence of `Dmat` with a real diagonal matrix. -/
theorem dmat_scale (r : Fin 3 → ℝ) (a b c : Fin 3 → ℝ) (g h : ℝ) :
    (diagonal fun i => (r i : ℂ)) * Dmat a b c g h * (diagonal fun i => (r i : ℂ)) =
      Dmat ![r 0 * r 0 * a 0, r 1 * r 1 * a 1, r 2 * r 2 * a 2] ![r 1 * r 2 * b 0, r 0 * r 2 * b 1, r 0 * r 1 * b 2]
        ![r 1 * r 2 * c 0, r 0 * r 2 * c 1, r 0 * r 1 * c 2] g h := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [Dmat, zc, Complex.mul_re, Complex.mul_im] <;> ring

/-- `Dmat` is linear in its real data. -/
theorem dmat_sum {n : ℕ} (mu : Fin n → ℝ) (a b c : Fin n → Fin 3 → ℝ) (g h : ℝ) :
    Dmat (fun i => ∑ t, mu t * a t i) (fun i => ∑ t, mu t * b t i) (fun i => ∑ t, mu t * c t i) g h
      = ∑ t, ((mu t : ℝ) : ℂ) • Dmat (a t) (b t) (c t) g h := by
  ext i j
  rw [Matrix.sum_apply]
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [Dmat, zc, Complex.mul_re, Complex.mul_im, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib] <;>
    (refine Finset.sum_congr rfl fun t _ => ?_; ring)

noncomputable def rA (T : Tab) : Fin 3 → ℝ := ![√(A1 T), √(A2 T), √(A3 T)]

/-- The scaled matrix. -/
noncomputable def Hm (T : Tab) : Matrix (Fin 3) (Fin 3) ℂ :=
  Dmat ![A1 T, A2 T, A3 T]
    ![√(Zt T * P13 T * P12 T / P23 T) * H1 T, √(Zt T * P12 T * P23 T / P13 T) * H2 T,
      √(Zt T * P13 T * P23 T / P12 T) * H3 T]
    ![-1 / 2 * d1 T, -1 / 2 * d2 T, -1 / 2 * d3 T] (√(1 - inv7 T 0 ^ 2)) (inv7 T 0)

theorem sqrt_hh {Z a b c a' b' H : ℝ} (hZ : 0 < Z) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ha' : 0 < a') (hb' : 0 < b') :
    √(a * a') * √(b * b') * hh Z H a b c = √(Z * a' * b' / c) * H := by
  rw [hh, ← Real.sqrt_mul (by positivity)]
  have e : Z * a' * b' / c = (a * a' * (b * b')) * (Z / (a * b * c)) := by field_simp
  rw [e, Real.sqrt_mul (show 0 ≤ a * a' * (b * b') by positivity)]; ring

theorem sqrt_cc {d A B : ℝ} (hA : 0 < A) (hB : 0 < B) : √A * √B * cc d A B = -1 / 2 * d := by
  rw [cc, Real.sqrt_mul hA.le]
  have := Real.sqrt_pos.2 hA; have := Real.sqrt_pos.2 hB
  field_simp

theorem Hm_eq (T : Tab) (h : Pos T) :
    Hm T = (diagonal fun i => (rA T i : ℂ)) * Mx (inv7 T 0) (inv7 T) * (diagonal fun i => (rA T i : ℂ)) := by
  obtain ⟨hZ, k1, k2, k3, k12, k13, k23⟩ := h
  have a1 : 0 < A1 T := mul_pos k1 k23
  have a2 : 0 < A2 T := mul_pos k2 k13
  have a3 : 0 < A3 T := mul_pos k3 k12
  rw [Mx, dmat_scale, Hm]
  congr 1
  · funext i; fin_cases i <;> simp [rA, Real.mul_self_sqrt a1.le, Real.mul_self_sqrt a2.le, Real.mul_self_sqrt a3.le]
  · have e1 := sqrt_hh (H := H1 T) hZ k2 k3 k23 k13 k12
    have e2 := sqrt_hh (H := H2 T) hZ k1 k3 k13 k23 k12
    have e3 := sqrt_hh (H := H3 T) hZ k1 k2 k12 k23 k13
    funext i; fin_cases i
    · exact e1.symm
    · refine Eq.trans ?_ e2.symm
      change √(Zt T * P12 T * P23 T / P13 T) * H2 T = _
      rw [mul_right_comm (Zt T)]
    · refine Eq.trans ?_ e3.symm
      change √(Zt T * P13 T * P23 T / P12 T) * H3 T = _
      rw [mul_right_comm (Zt T)]
  · funext i; fin_cases i
    · exact (sqrt_cc a2 a3).symm
    · exact (sqrt_cc a1 a3).symm
    · exact (sqrt_cc a1 a2).symm

/-- Quantities that depend only on the table without the label 0. -/
theorem shared {T S : Tab} (h : iso0 S = iso0 T) : Zt S = Zt T ∧ P12 S = P12 T ∧ P13 S = P13 T ∧ P23 S = P23 T ∧
    H0 S = H0 T := by
  have h9 := congrFun h 9; have h10 := congrFun h 10; have h12 := congrFun h 12; have h13 := congrFun h 13
  have h14 := congrFun h 14
  simp only [iso0, Matrix.cons_val] at h9 h10 h12 h13 h14
  simp only [Zt_eq, P12, P13, P23, H0]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem Hm_sum {n : ℕ} {T : Tab} {Ts : Fin n → Tab} {mu : Fin n → ℝ} (h : ∀ a, iso0 (Ts a) = iso0 T)
    (hs : T - iso0 T = ∑ a, mu a • (Ts a - iso0 T)) : Hm T = ∑ a, ((mu a : ℝ) : ℂ) • Hm (Ts a) := by
  have e : ∀ k : Fin 15, iso0 T k = 0 → T k = ∑ a, mu a * Ts a k := by
    intro k hk
    have := congrFun hs k
    simpa [Finset.sum_apply, hk] using this
  have e0 := e 0 (by simp [iso0]); have e1 := e 1 (by simp [iso0]); have e2 := e 2 (by simp [iso0])
  have e3 := e 3 (by simp [iso0]); have e4 := e 4 (by simp [iso0]); have e5 := e 5 (by simp [iso0])
  have e6 := e 6 (by simp [iso0]); have e7 := e 7 (by simp [iso0]); have e8 := e 8 (by simp [iso0])
  have e11 := e 11 (by simp [iso0])
  have sh := fun a => shared (h a)
  have p1 : P01 T = ∑ a, mu a * P01 (Ts a) := by
    simp only [P01, mul_add, Finset.sum_add_distrib, ← e0, ← e1, ← e2, ← e3, ← e4]
  have p2 : P02 T = ∑ a, mu a * P02 (Ts a) := by
    simp only [P02, mul_add, Finset.sum_add_distrib, ← e0, ← e1, ← e5, ← e6, ← e7]
  have p3 : P03 T = ∑ a, mu a * P03 (Ts a) := by
    simp only [P03, mul_add, Finset.sum_add_distrib, ← e0, ← e2, ← e5, ← e8, ← e11]
  have q1 : H1 T = ∑ a, mu a * H1 (Ts a) := by
    simp only [H1, mul_add, Finset.sum_add_distrib, ← e0, ← e5]
  have q2 : H2 T = ∑ a, mu a * H2 (Ts a) := by
    simp only [H2, mul_add, Finset.sum_add_distrib, ← e0, ← e2]
  have q3 : H3 T = ∑ a, mu a * H3 (Ts a) := by
    simp only [H3, mul_add, Finset.sum_add_distrib, ← e0, ← e1]
  have w0 : Wt T = ∑ a, mu a * Wt (Ts a) := e0
  have w1 : F1 T = ∑ a, mu a * F1 (Ts a) := e3
  have w2 : F2 T = ∑ a, mu a * F2 (Ts a) := e6
  have w3 : F3 T = ∑ a, mu a * F3 (Ts a) := e8
  have hh0 : ∀ a, inv7 (Ts a) 0 = inv7 T 0 := by
    intro a
    obtain ⟨s1, s2, s3, s4, s5⟩ := sh a
    change hh _ _ _ _ _ = hh _ _ _ _ _
    rw [s1, s2, s3, s4, s5]
  have key : ∀ a, Hm (Ts a) = Dmat ![P01 (Ts a) * P23 T, P02 (Ts a) * P13 T, P03 (Ts a) * P12 T]
    ![√(Zt T * P13 T * P12 T / P23 T) * H1 (Ts a), √(Zt T * P12 T * P23 T / P13 T) * H2 (Ts a),
      √(Zt T * P13 T * P23 T / P12 T) * H3 (Ts a)]
    ![-1 / 2 * (P02 (Ts a) * P13 T + P03 (Ts a) * P12 T - P01 (Ts a) * P23 T + Zt T * L1 (Ts a)),
      -1 / 2 * (P01 (Ts a) * P23 T + P03 (Ts a) * P12 T - P02 (Ts a) * P13 T + Zt T * L2 (Ts a)),
      -1 / 2 * (P01 (Ts a) * P23 T + P02 (Ts a) * P13 T - P03 (Ts a) * P12 T + Zt T * L3 (Ts a))]
    (√(1 - inv7 T 0 ^ 2)) (inv7 T 0) := by
    intro a
    obtain ⟨s1, s2, s3, s4, s5⟩ := sh a
    rw [Hm, hh0]
    simp only [d1, d2, d3, A1, A2, A3, s1, s2, s3, s4]
    congr 1
    funext i; fin_cases i <;> simp <;> ring
  simp only [key]
  rw [← dmat_sum, Hm]
  congr 1
  · funext i; fin_cases i
    · change A1 T = ∑ a, mu a * (P01 (Ts a) * P23 T)
      rw [A1, p1, Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
    · change A2 T = ∑ a, mu a * (P02 (Ts a) * P13 T)
      rw [A2, p2, Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
    · change A3 T = ∑ a, mu a * (P03 (Ts a) * P12 T)
      rw [A3, p3, Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
  · funext i; fin_cases i
    · change _ * H1 T = ∑ a, mu a * (_ * H1 (Ts a))
      rw [q1, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    · change _ * H2 T = ∑ a, mu a * (_ * H2 (Ts a))
      rw [q2, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    · change _ * H3 T = ∑ a, mu a * (_ * H3 (Ts a))
      rw [q3, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
  · have lin : ∀ (c1 c2 c3 c4 c5 c6 c7 : ℝ), c1 * P01 T + c2 * P02 T + c3 * P03 T + c4 * Wt T + c5 * F1 T + c6 * F2 T
        + c7 * F3 T = ∑ a, mu a * (c1 * P01 (Ts a) + c2 * P02 (Ts a) + c3 * P03 (Ts a) + c4 * Wt (Ts a)
          + c5 * F1 (Ts a) + c6 * F2 (Ts a) + c7 * F3 (Ts a)) := by
      intro c1 c2 c3 c4 c5 c6 c7
      rw [p1, p2, p3, w0, w1, w2, w3]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    funext i; fin_cases i
    · change -1 / 2 * d1 T = ∑ a, mu a * (-1 / 2 * (P02 (Ts a) * P13 T + P03 (Ts a) * P12 T - P01 (Ts a) * P23 T
        + Zt T * L1 (Ts a)))
      refine Eq.trans ?_ ((lin (1/2 * P23 T) (-1/2 * P13 T) (-1/2 * P12 T) (-1/2 * Zt T) (-1/2 * Zt T) (1/2 * Zt T)
        (1/2 * Zt T)).trans (Finset.sum_congr rfl fun a _ => ?_))
      · simp only [d1, A1, A2, A3, L1]; ring
      · simp only [L1]; ring
    · change -1 / 2 * d2 T = ∑ a, mu a * (-1 / 2 * (P01 (Ts a) * P23 T + P03 (Ts a) * P12 T - P02 (Ts a) * P13 T
        + Zt T * L2 (Ts a)))
      refine Eq.trans ?_ ((lin (-1/2 * P23 T) (1/2 * P13 T) (-1/2 * P12 T) (-1/2 * Zt T) (1/2 * Zt T) (-1/2 * Zt T)
        (1/2 * Zt T)).trans (Finset.sum_congr rfl fun a _ => ?_))
      · simp only [d2, A1, A2, A3, L2]; ring
      · simp only [L2]; ring
    · change -1 / 2 * d3 T = ∑ a, mu a * (-1 / 2 * (P01 (Ts a) * P23 T + P02 (Ts a) * P13 T - P03 (Ts a) * P12 T
        + Zt T * L3 (Ts a)))
      refine Eq.trans ?_ ((lin (-1/2 * P23 T) (-1/2 * P13 T) (1/2 * P12 T) (-1/2 * Zt T) (1/2 * Zt T) (1/2 * Zt T)
        (-1/2 * Zt T)).trans (Finset.sum_congr rfl fun a _ => ?_))
      · simp only [d3, A1, A2, A3, L3]; ring
      · simp only [L3]; ring

theorem rA_diag (T : Tab) : ((diagonal fun i => (rA T i : ℂ)) : Matrix (Fin 3) (Fin 3) ℂ)ᴴ
    = diagonal fun i => (rA T i : ℂ) := by
  rw [Matrix.diagonal_conjTranspose]; congr 1

/-- Strictly positive points of the closed region have `h_0 < 1`. -/
theorem h0_lt {T : Tab} (hT : Admissible T) (hg : Good T) (hp : 0 < Ph T) : inv7 T 0 ^ 2 < 1 := by
  have h1 := (allSigns_iff_closure T hT.nn hT.pos).1 ((good_iff_allSigns hT.nn).1 hg)
  exact (reg_of_CReg _ (closure_Reg_subset h1) ((Ph_pos_iff T hT.pos).1 hp)).1

theorem fibre2_pf' : fibre2_st := by
  intro n T Ts mu hT hTs hg hiso hmu hsum ⟨b, hb, hPb⟩
  have hh0 : ∀ a, inv7 (Ts a) 0 = inv7 T 0 := by
    intro a
    obtain ⟨s1, s2, s3, s4, s5⟩ := shared (hiso a)
    change hh _ _ _ _ _ = hh _ _ _ _ _
    rw [s1, s2, s3, s4, s5]
  have hx : inv7 T 0 ^ 2 < 1 := by rw [← hh0 b]; exact h0_lt (hTs b) (hg b) hPb
  have hxa : ∀ a, inv7 (Ts a) 0 ^ 2 < 1 := fun a => by rw [hh0 a]; exact hx
  have g0 : 0 < √(1 - inv7 T 0 ^ 2) := Real.sqrt_pos.2 (by linarith)
  have psd : ∀ a, (Hm (Ts a)).PosSemidef := by
    intro a
    have h1 := (criterion_lt (Ts a) (hTs a) (hxa a)).1 ((good_iff_allSigns (hTs a).nn).1 (hg a))
    have h2 := h1.conjTranspose_mul_mul_same (diagonal fun i => (rA (Ts a) i : ℂ))
    rwa [rA_diag, ← Hm_eq _ (hTs a).pos] at h2
  have rpos : ∀ S : Tab, Admissible S → ∀ i, 0 < rA S i := by
    intro S hS i
    obtain ⟨_, k1, k2, k3, k12, k13, k23⟩ := hS.pos
    fin_cases i
    · exact Real.sqrt_pos.2 (mul_pos k1 k23)
    · exact Real.sqrt_pos.2 (mul_pos k2 k13)
    · exact Real.sqrt_pos.2 (mul_pos k3 k12)
  have inj : ∀ S : Tab, Admissible S →
      Function.Injective ((diagonal fun i => (rA S i : ℂ)) : Matrix (Fin 3) (Fin 3) ℂ).mulVec := by
    intro S hS x y hxy
    funext i
    have := congrFun hxy i
    rw [Matrix.mulVec_diagonal, Matrix.mulVec_diagonal] at this
    exact mul_left_cancel₀ (by exact_mod_cast (rpos S hS i).ne') this
  have pdb : (Hm (Ts b)).PosDef := by
    have h1 := (criterion_lt (Ts b) (hTs b) (hxa b)).1 ((good_iff_allSigns (hTs b).nn).1 (hg b))
    have h2 : (Mx (inv7 (Ts b) 0) (inv7 (Ts b))).PosDef := by
      rw [h1.posDef_iff_det_ne_zero]
      intro h0
      have h3 := Mx_det (inv7 (Ts b) 0) (hxa b) (inv7 (Ts b)) rfl
      rw [h0, Complex.zero_re] at h3
      have h4 := (Ph_pos_iff (Ts b) (hTs b).pos).1 hPb
      have h5 : 0 < √(1 - inv7 (Ts b) 0 ^ 2) := by rw [hh0]; exact g0
      exact absurd h3 (mul_pos h5 h4).ne
    have h3 := h2.conjTranspose_mul_mul_same (inj _ (hTs b))
    rwa [rA_diag, ← Hm_eq _ (hTs b).pos] at h3
  have pd : (Hm T).PosDef := by
    rw [Hm_sum hiso hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
    refine Matrix.PosDef.add_posSemidef (pdb.smul (by exact_mod_cast hb)) ?_
    exact Matrix.posSemidef_sum _ fun a _ => (psd a).smul (by exact_mod_cast hmu a)
  -- back to the unscaled matrix
  have pdM : (Mx (inv7 T 0) (inv7 T)).PosDef := by
    set R : Matrix (Fin 3) (Fin 3) ℂ := diagonal fun i => ((rA T i)⁻¹ : ℂ) with hR
    have hRR : (diagonal fun i => (rA T i : ℂ)) * R = 1 := by
      rw [hR, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; funext i
      exact mul_inv_cancel₀ (by exact_mod_cast (rpos T hT i).ne')
    have hRR' : R * (diagonal fun i => (rA T i : ℂ)) = 1 := by
      rw [hR, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; funext i
      exact inv_mul_cancel₀ (by exact_mod_cast (rpos T hT i).ne')
    have hRh : Rᴴ = R := by
      rw [hR, Matrix.diagonal_conjTranspose]; congr 1; funext i; simp
    have injR : Function.Injective R.mulVec := by
      intro x y hxy
      have h1 := congrArg (Matrix.mulVec (diagonal fun i => (rA T i : ℂ))) hxy
      simpa [Matrix.mulVec_mulVec, hRR] using h1
    have h1 := pd.conjTranspose_mul_mul_same injR
    rw [hRh, Hm_eq T hT.pos] at h1
    have h2 : R * ((diagonal fun i => (rA T i : ℂ)) * Mx (inv7 T 0) (inv7 T) * (diagonal fun i => (rA T i : ℂ))) * R
        = Mx (inv7 T 0) (inv7 T) := by
      simp only [Matrix.mul_assoc]
      rw [hRR, Matrix.mul_one, ← Matrix.mul_assoc, hRR', Matrix.one_mul]
    rwa [h2] at h1
  refine ⟨(good_iff_allSigns hT.nn).2 ((criterion_lt T hT hx).2 pdM.posSemidef), (Ph_pos_iff T hT.pos).2 ?_⟩
  have h3 := ((posDef_iff_leading_minors_pos (Mx_herm _ _)).1 pdM).2.2
  rw [Mx_det _ hx _ rfl] at h3
  exact (pos_iff_pos_of_mul_pos h3).1 g0

end Three.CorrelationAux
