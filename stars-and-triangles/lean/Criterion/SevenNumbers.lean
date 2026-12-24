import Criterion.Tables

/-! # The seven numbers of a table, and the step of adding one terminal edge -/

namespace KGW.PS

/-- `H sqrt(Z / (P P' P''))`. -/
noncomputable def hh (Z H a b c : ℝ) : ℝ := H * Real.sqrt (Z / (a * b * c))
/-- `- d / (2 sqrt(A A'))`. -/
noncomputable def cc (d A B : ℝ) : ℝ := -d / (2 * Real.sqrt (A * B))

/-- `A_1 = P01 P23`, `A_2 = P02 P13`, `A_3 = P03 P12`. -/
noncomputable def A1 (T : Table ℝ) : ℝ := P01 T * P23 T
noncomputable def A2 (T : Table ℝ) : ℝ := P02 T * P13 T
noncomputable def A3 (T : Table ℝ) : ℝ := P03 T * P12 T
/-- `d_k = (A_1 + A_2 + A_3) - A_k - (A_k - Z (W + 2 F_k - (F_1 + F_2 + F_3)))`. -/
noncomputable def d1 (T : Table ℝ) : ℝ := (A1 T + A2 T + A3 T) - A1 T - (A1 T - Zt T * L1 T)
noncomputable def d2 (T : Table ℝ) : ℝ := (A1 T + A2 T + A3 T) - A2 T - (A2 T - Zt T * L2 T)
noncomputable def d3 (T : Table ℝ) : ℝ := (A1 T + A2 T + A3 T) - A3 T - (A3 T - Zt T * L3 T)

/-- The seven numbers `(h0, h1, h2, h3, c1, c2, c3)` of a table. -/
noncomputable def inv7 (T : Table ℝ) : Fin 7 → ℝ :=
  ![hh (Zt T) (H0 T) (P12 T) (P13 T) (P23 T), hh (Zt T) (H1 T) (P02 T) (P03 T) (P23 T),
    hh (Zt T) (H2 T) (P01 T) (P03 T) (P13 T), hh (Zt T) (H3 T) (P01 T) (P02 T) (P12 T),
    cc (d1 T) (A2 T) (A3 T), cc (d2 T) (A1 T) (A3 T), cc (d3 T) (A1 T) (A2 T)]

/-- Positive total and positive pair marginals. -/
def Pos (T : Table ℝ) : Prop :=
  0 < Zt T ∧ 0 < P01 T ∧ 0 < P02 T ∧ 0 < P03 T ∧ 0 < P12 T ∧ 0 < P13 T ∧ 0 < P23 T

theorem hh_eq (Z H a b c : ℝ) (hZ : 0 < Z) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    H = Z * (hh Z H a b c * (Real.sqrt (a/Z) * Real.sqrt (b/Z) * Real.sqrt (c/Z))) := by
  have e : Real.sqrt (Z / (a*b*c)) * (Real.sqrt (a/Z) * Real.sqrt (b/Z) * Real.sqrt (c/Z)) = 1/Z := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_mul (by positivity)]
    rw [show Z / (a*b*c) * (a/Z * (b/Z) * (c/Z)) = (1/Z)^2 by field_simp]
    exact Real.sqrt_sq (by positivity)
  rw [hh, mul_assoc H, e]; field_simp

theorem cc_eq (Z d a b c e : ℝ) (hZ : 0 < Z) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e) :
    d = -2 * cc d (a*b) (c*e) * Z^2 * (Real.sqrt (a/Z) * Real.sqrt (b/Z))
      * (Real.sqrt (c/Z) * Real.sqrt (e/Z)) := by
  have e1 : (Real.sqrt (a/Z) * Real.sqrt (b/Z)) * (Real.sqrt (c/Z) * Real.sqrt (e/Z))
      = Real.sqrt (a*b*(c*e)) / Z^2 := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_mul (by positivity)]
    rw [show a/Z * (b/Z) * (c/Z * (e/Z)) = (a*b*(c*e)) / (Z^2)^2 by field_simp]
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
  have hs : 0 < Real.sqrt (a*b*(c*e)) := Real.sqrt_pos.mpr (by positivity)
  rw [mul_assoc _ (Real.sqrt (a/Z) * Real.sqrt (b/Z)), e1, cc]
  field_simp

/-- `q_ij = sqrt(P_ij / Z)`. -/
noncomputable def q (Z p : ℝ) : ℝ := Real.sqrt (p / Z)

theorem q_pos {Z p : ℝ} (hZ : 0 < Z) (hp : 0 < p) : 0 < q Z p := Real.sqrt_pos.mpr (by positivity)
theorem q_sq {Z p : ℝ} (hZ : 0 < Z) (hp : 0 < p) : p = Z * (q Z p)^2 := by
  rw [q, Real.sq_sqrt (by positivity)]; field_simp

/-- The coordinates of a table in terms of the seven numbers and the pair marginals. -/
theorem base (T : Table ℝ) (h : Pos T) :
    H0 T = Zt T * (inv7 T 0 * (q (Zt T) (P12 T) * q (Zt T) (P13 T) * q (Zt T) (P23 T))) ∧
    H1 T = Zt T * (inv7 T 1 * (q (Zt T) (P02 T) * q (Zt T) (P03 T) * q (Zt T) (P23 T))) ∧
    H2 T = Zt T * (inv7 T 2 * (q (Zt T) (P01 T) * q (Zt T) (P03 T) * q (Zt T) (P13 T))) ∧
    H3 T = Zt T * (inv7 T 3 * (q (Zt T) (P01 T) * q (Zt T) (P02 T) * q (Zt T) (P12 T))) ∧
    L1 T = Zt T * (-2*inv7 T 4*(q (Zt T) (P02 T)*q (Zt T) (P13 T))*(q (Zt T) (P03 T)*q (Zt T) (P12 T))
      + (q (Zt T) (P01 T)*q (Zt T) (P23 T))^2 - (q (Zt T) (P02 T)*q (Zt T) (P13 T))^2
      - (q (Zt T) (P03 T)*q (Zt T) (P12 T))^2) ∧
    L2 T = Zt T * (-2*inv7 T 5*(q (Zt T) (P01 T)*q (Zt T) (P23 T))*(q (Zt T) (P03 T)*q (Zt T) (P12 T))
      - (q (Zt T) (P01 T)*q (Zt T) (P23 T))^2 + (q (Zt T) (P02 T)*q (Zt T) (P13 T))^2
      - (q (Zt T) (P03 T)*q (Zt T) (P12 T))^2) ∧
    L3 T = Zt T * (-2*inv7 T 6*(q (Zt T) (P01 T)*q (Zt T) (P23 T))*(q (Zt T) (P02 T)*q (Zt T) (P13 T))
      - (q (Zt T) (P01 T)*q (Zt T) (P23 T))^2 - (q (Zt T) (P02 T)*q (Zt T) (P13 T))^2
      + (q (Zt T) (P03 T)*q (Zt T) (P12 T))^2) := by
  obtain ⟨hZ, h01, h02, h03, h12, h13, h23⟩ := h
  have c1 := cc_eq (Zt T) (d1 T) (P02 T) (P13 T) (P03 T) (P12 T) hZ h02 h13 h03 h12
  have c2 := cc_eq (Zt T) (d2 T) (P01 T) (P23 T) (P03 T) (P12 T) hZ h01 h23 h03 h12
  have c3 := cc_eq (Zt T) (d3 T) (P01 T) (P23 T) (P02 T) (P13 T) hZ h01 h23 h02 h13
  have i4 : inv7 T 4 = cc (d1 T) (P02 T * P13 T) (P03 T * P12 T) := rfl
  have i5 : inv7 T 5 = cc (d2 T) (P01 T * P23 T) (P03 T * P12 T) := rfl
  have i6 : inv7 T 6 = cc (d3 T) (P01 T * P23 T) (P02 T * P13 T) := rfl
  rw [← i4] at c1; rw [← i5] at c2; rw [← i6] at c3
  have s01 := q_sq hZ h01
  have s02 := q_sq hZ h02
  have s03 := q_sq hZ h03
  have s12 := q_sq hZ h12
  have s13 := q_sq hZ h13
  have s23 := q_sq hZ h23
  refine ⟨hh_eq _ _ _ _ _ hZ h12 h13 h23, hh_eq _ _ _ _ _ hZ h02 h03 h23,
    hh_eq _ _ _ _ _ hZ h01 h03 h13, hh_eq _ _ _ _ _ hZ h01 h02 h12, ?_, ?_, ?_⟩
  · apply mul_left_cancel₀ hZ.ne'
    have e : d1 T = (P01 T * P23 T + P02 T * P13 T + P03 T * P12 T)
        - 2 * A1 T + Zt T * L1 T := by
      simp only [d1, A1, A2, A3]; ring
    simp only [A1] at e
    simp only [q] at s01 s02 s03 s12 s13 s23 ⊢
    linear_combination c1 - e + (P23 T * s01 + Zt T * Real.sqrt (P01 T / Zt T)^2 * s23) - (P13 T * s02 + Zt T * Real.sqrt (P02 T / Zt T)^2 * s13) - (P12 T * s03 + Zt T * Real.sqrt (P03 T / Zt T)^2 * s12)
  · apply mul_left_cancel₀ hZ.ne'
    have e : d2 T = (P01 T * P23 T + P02 T * P13 T + P03 T * P12 T)
        - 2 * A2 T + Zt T * L2 T := by
      simp only [d2, A1, A2, A3]; ring
    simp only [A2] at e
    simp only [q] at s01 s02 s03 s12 s13 s23 ⊢
    linear_combination c2 - e - (P23 T * s01 + Zt T * Real.sqrt (P01 T / Zt T)^2 * s23) + (P13 T * s02 + Zt T * Real.sqrt (P02 T / Zt T)^2 * s13) - (P12 T * s03 + Zt T * Real.sqrt (P03 T / Zt T)^2 * s12)
  · apply mul_left_cancel₀ hZ.ne'
    have e : d3 T = (P01 T * P23 T + P02 T * P13 T + P03 T * P12 T)
        - 2 * A3 T + Zt T * L3 T := by
      simp only [d3, A1, A2, A3]; ring
    simp only [A3] at e
    simp only [q] at s01 s02 s03 s12 s13 s23 ⊢
    linear_combination c3 - e - (P23 T * s01 + Zt T * Real.sqrt (P01 T / Zt T)^2 * s23) - (P13 T * s02 + Zt T * Real.sqrt (P02 T / Zt T)^2 * s13) + (P12 T * s03 + Zt T * Real.sqrt (P03 T / Zt T)^2 * s12)

end KGW.PS
