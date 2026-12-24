import Criterion.Comparison

/-! # Tables rebuilt from the seven numbers, tilts, and limits -/

namespace KGW.PS

set_option maxRecDepth 20000

open Filter Topology

/-- The table with given marginals. -/
def mk (Z p01 p02 p03 p12 p13 p23 h0 h1 h2 h3 w f1 f2 f3 : ℝ) : Table ℝ :=
  ![w, h3 - w, h2 - w, f1, p01 - h2 - h3 + w - f1, h1 - w, f2, p02 - h1 - h3 + w - f2, f3, h0 - w,
    p12 - h0 - h3 + w - f3, p03 - h1 - h2 + w - f3, p13 - h0 - h2 + w - f2,
    p23 - h0 - h1 + w - f1,
    Z - (p01 + p02 + p03 + p12 + p13 + p23) + 2*(h0+h1+h2+h3) - 3*w + (f1+f2+f3)]

theorem mk_marg (Z p01 p02 p03 p12 p13 p23 h0 h1 h2 h3 w f1 f2 f3 : ℝ) :
    let T := mk Z p01 p02 p03 p12 p13 p23 h0 h1 h2 h3 w f1 f2 f3
    Zt T = Z ∧ P01 T = p01 ∧ P02 T = p02 ∧ P03 T = p03 ∧ P12 T = p12 ∧ P13 T = p13 ∧ P23 T = p23 ∧
    H0 T = h0 ∧ H1 T = h1 ∧ H2 T = h2 ∧ H3 T = h3 ∧ Wt T = w ∧ F1 T = f1 ∧ F2 T = f2 ∧ F3 T = f3 := by
  intro T
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [T, mk, Zt_eq, P01, P02, P03, P12, P13, P23, H0, H1, H2, H3, Wt, F1, F2, F3,
      Matrix.cons_val] <;> ring

theorem mk_self (T : Table ℝ) : mk (Zt T) (P01 T) (P02 T) (P03 T) (P12 T) (P13 T) (P23 T)
    (H0 T) (H1 T) (H2 T) (H3 T) (Wt T) (F1 T) (F2 T) (F3 T) = T := by
  funext i
  fin_cases i <;>
    simp [mk, Zt_eq, P01, P02, P03, P12, P13, P23, H0, H1, H2, H3, Wt, F1, F2, F3] <;> ring

/-- `l_1` from the numbers `c1` and the pair marginals (`x = q01 q23`, `y = q02 q13`, `z = q03 q12`). -/
def ll (Z c x y z : ℝ) : ℝ := Z * (-2*c*y*z + x^2 - y^2 - z^2)

/-- A table is determined by its seven numbers once `Z`, `P` are given. -/
theorem inv7_unique (T : Table ℝ) (h : Pos T) (v : Fin 7 → ℝ)
    (e0 : H0 T = Zt T * (v 0 * (q (Zt T) (P12 T) * q (Zt T) (P13 T) * q (Zt T) (P23 T))))
    (e1 : H1 T = Zt T * (v 1 * (q (Zt T) (P02 T) * q (Zt T) (P03 T) * q (Zt T) (P23 T))))
    (e2 : H2 T = Zt T * (v 2 * (q (Zt T) (P01 T) * q (Zt T) (P03 T) * q (Zt T) (P13 T))))
    (e3 : H3 T = Zt T * (v 3 * (q (Zt T) (P01 T) * q (Zt T) (P02 T) * q (Zt T) (P12 T))))
    (g1 : L1 T = ll (Zt T) (v 4) (q (Zt T) (P01 T)*q (Zt T) (P23 T))
      (q (Zt T) (P02 T)*q (Zt T) (P13 T)) (q (Zt T) (P03 T)*q (Zt T) (P12 T)))
    (g2 : L2 T = ll (Zt T) (v 5) (q (Zt T) (P02 T)*q (Zt T) (P13 T))
      (q (Zt T) (P01 T)*q (Zt T) (P23 T)) (q (Zt T) (P03 T)*q (Zt T) (P12 T)))
    (g3 : L3 T = ll (Zt T) (v 6) (q (Zt T) (P03 T)*q (Zt T) (P12 T))
      (q (Zt T) (P01 T)*q (Zt T) (P23 T)) (q (Zt T) (P02 T)*q (Zt T) (P13 T))) :
    inv7 T = v := by
  obtain ⟨E0, E1, E2, E3, G1, G2, G3⟩ := base T h
  obtain ⟨hZ, k01, k02, k03, k12, k13, k23⟩ := h
  have q1 := q_pos hZ k01
  have q2 := q_pos hZ k02
  have q3 := q_pos hZ k03
  have q4 := q_pos hZ k12
  have q5 := q_pos hZ k13
  have q6 := q_pos hZ k23
  have aux : ∀ a b K : ℝ, 0 < K → Zt T * (a * K) = Zt T * (b * K) → a = b := by
    intro a b K hK hh
    exact mul_right_cancel₀ hK.ne' (mul_left_cancel₀ hZ.ne' hh)
  have aux2 : ∀ a b y z : ℝ, 0 < y → 0 < z →
      Zt T * (-2*a*y*z) = Zt T * (-2*b*y*z) → a = b := by
    intro a b y z hy hz hh
    have h1 := mul_left_cancel₀ hZ.ne' hh
    have h2 : a * (y*z) = b * (y*z) := by linarith
    exact mul_right_cancel₀ (mul_pos hy hz).ne' h2
  have p1 := mul_pos q1 q6
  have p2 := mul_pos q2 q5
  have p3 := mul_pos q3 q4
  unfold ll at g1 g2 g3
  funext i
  fin_cases i
  · exact aux _ _ _ (by positivity) (E0.symm.trans e0)
  · exact aux _ _ _ (by positivity) (E1.symm.trans e1)
  · exact aux _ _ _ (by positivity) (E2.symm.trans e2)
  · exact aux _ _ _ (by positivity) (E3.symm.trans e3)
  · refine aux2 (inv7 T 4) (v 4) _ _ p2 p3 ?_
    linear_combination g1 - G1
  · refine aux2 (inv7 T 5) (v 5) _ _ p1 p3 ?_
    linear_combination g2 - G2
  · refine aux2 (inv7 T 6) (v 6) _ _ p1 p2 ?_
    linear_combination g3 - G3

/-- The table with the total, the pair marginals and the four-point weight of `T`, and with the seven numbers `v`. -/
noncomputable def Bv (T : Table ℝ) (v : Fin 7 → ℝ) : Table ℝ :=
  let Z := Zt T
  let a := q Z (P01 T); let b := q Z (P02 T); let c := q Z (P03 T)
  let d := q Z (P12 T); let e := q Z (P13 T); let f := q Z (P23 T)
  let l1 := ll Z (v 4) (a*f) (b*e) (c*d)
  let l2 := ll Z (v 5) (b*e) (a*f) (c*d)
  let l3 := ll Z (v 6) (c*d) (a*f) (b*e)
  mk Z (P01 T) (P02 T) (P03 T) (P12 T) (P13 T) (P23 T) (Z*(v 0*(d*e*f))) (Z*(v 1*(b*c*f)))
    (Z*(v 2*(a*c*e))) (Z*(v 3*(a*b*d))) (Wt T) (Wt T - (l2+l3)/2) (Wt T - (l1+l3)/2)
    (Wt T - (l1+l2)/2)

theorem Bv_inv (T : Table ℝ) (h : Pos T) (v : Fin 7 → ℝ) : Pos (Bv T v) ∧ inv7 (Bv T v) = v := by
  have m := mk_marg (Zt T) (P01 T) (P02 T) (P03 T) (P12 T) (P13 T) (P23 T)
    (Zt T*(v 0*(q (Zt T) (P12 T)*q (Zt T) (P13 T)*q (Zt T) (P23 T))))
    (Zt T*(v 1*(q (Zt T) (P02 T)*q (Zt T) (P03 T)*q (Zt T) (P23 T))))
    (Zt T*(v 2*(q (Zt T) (P01 T)*q (Zt T) (P03 T)*q (Zt T) (P13 T))))
    (Zt T*(v 3*(q (Zt T) (P01 T)*q (Zt T) (P02 T)*q (Zt T) (P12 T)))) (Wt T)
    (Wt T - (ll (Zt T) (v 5) (q (Zt T) (P02 T)*q (Zt T) (P13 T)) (q (Zt T) (P01 T)*q (Zt T) (P23 T))
        (q (Zt T) (P03 T)*q (Zt T) (P12 T))
      + ll (Zt T) (v 6) (q (Zt T) (P03 T)*q (Zt T) (P12 T)) (q (Zt T) (P01 T)*q (Zt T) (P23 T))
        (q (Zt T) (P02 T)*q (Zt T) (P13 T)))/2)
    (Wt T - (ll (Zt T) (v 4) (q (Zt T) (P01 T)*q (Zt T) (P23 T)) (q (Zt T) (P02 T)*q (Zt T) (P13 T))
        (q (Zt T) (P03 T)*q (Zt T) (P12 T))
      + ll (Zt T) (v 6) (q (Zt T) (P03 T)*q (Zt T) (P12 T)) (q (Zt T) (P01 T)*q (Zt T) (P23 T))
        (q (Zt T) (P02 T)*q (Zt T) (P13 T)))/2)
    (Wt T - (ll (Zt T) (v 4) (q (Zt T) (P01 T)*q (Zt T) (P23 T)) (q (Zt T) (P02 T)*q (Zt T) (P13 T))
        (q (Zt T) (P03 T)*q (Zt T) (P12 T))
      + ll (Zt T) (v 5) (q (Zt T) (P02 T)*q (Zt T) (P13 T)) (q (Zt T) (P01 T)*q (Zt T) (P23 T))
        (q (Zt T) (P03 T)*q (Zt T) (P12 T)))/2)
  have hB : Bv T v = mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ := rfl
  simp only [← hB] at m
  obtain ⟨mZ, m01, m02, m03, m12, m13, m23, mH0, mH1, mH2, mH3, mW, mF1, mF2, mF3⟩ := m
  have hp : Pos (Bv T v) := by
    unfold Pos; rw [mZ, m01, m02, m03, m12, m13, m23]; exact h
  refine ⟨hp, inv7_unique _ hp v ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · rw [mZ, m12, m13, m23, mH0]
  · rw [mZ, m02, m03, m23, mH1]
  · rw [mZ, m01, m03, m13, mH2]
  · rw [mZ, m01, m02, m12, mH3]
  · rw [L1, mZ, m01, m02, m03, m12, m13, m23, mW, mF1, mF2, mF3]; ring
  · rw [L2, mZ, m01, m02, m03, m12, m13, m23, mW, mF1, mF2, mF3]; ring
  · rw [L3, mZ, m01, m02, m03, m12, m13, m23, mW, mF1, mF2, mF3]; ring

theorem Bv_self (T : Table ℝ) (h : Pos T) : Bv T (inv7 T) = T := by
  obtain ⟨E0, E1, E2, E3, G1, G2, G3⟩ := base T h
  have g1 : ll (Zt T) (inv7 T 4) (q (Zt T) (P01 T)*q (Zt T) (P23 T))
      (q (Zt T) (P02 T)*q (Zt T) (P13 T)) (q (Zt T) (P03 T)*q (Zt T) (P12 T)) = L1 T := by
    rw [G1, ll]
  have g2 : ll (Zt T) (inv7 T 5) (q (Zt T) (P02 T)*q (Zt T) (P13 T))
      (q (Zt T) (P01 T)*q (Zt T) (P23 T)) (q (Zt T) (P03 T)*q (Zt T) (P12 T)) = L2 T := by
    rw [G2, ll]; ring
  have g3 : ll (Zt T) (inv7 T 6) (q (Zt T) (P03 T)*q (Zt T) (P12 T))
      (q (Zt T) (P01 T)*q (Zt T) (P23 T)) (q (Zt T) (P02 T)*q (Zt T) (P13 T)) = L3 T := by
    rw [G3, ll]; ring
  have key := mk_self T
  simp only [Bv]
  rw [g1, g2, g3, ← E0, ← E1, ← E2, ← E3]
  convert key using 1
  congr 1 <;> simp only [L1, L2, L3] <;> ring

theorem continuous_Bv (T : Table ℝ) : Continuous (Bv T) := by
  rw [continuous_pi_iff]
  intro i
  fin_cases i <;> simp [Bv, mk, ll] <;> fun_prop

/-- The tilt: every terminal is kept with weight `e` and isolated with weight `1 - e`. -/
noncomputable def tl (e : ℝ) (T : Table ℝ) : Table ℝ :=
  mk (Zt T) (e^2*P01 T) (e^2*P02 T) (e^2*P03 T) (e^2*P12 T) (e^2*P13 T) (e^2*P23 T)
    (e^3*H0 T) (e^3*H1 T) (e^3*H2 T) (e^3*H3 T) (e^4*Wt T) (e^4*F1 T) (e^4*F2 T) (e^4*F3 T)

theorem q_tilt (Z p e : ℝ) (he : 0 ≤ e) : q Z (e^2*p) = e * q Z p := by
  rw [q, q, mul_div_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq he]

theorem tl_inv (T : Table ℝ) (h : Pos T) (e : ℝ) (he : 0 < e) :
    Pos (tl e T) ∧ inv7 (tl e T) = inv7 T := by
  have m := mk_marg (Zt T) (e^2*P01 T) (e^2*P02 T) (e^2*P03 T) (e^2*P12 T) (e^2*P13 T) (e^2*P23 T)
    (e^3*H0 T) (e^3*H1 T) (e^3*H2 T) (e^3*H3 T) (e^4*Wt T) (e^4*F1 T) (e^4*F2 T) (e^4*F3 T)
  have hB : tl e T = mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ := rfl
  simp only [← hB] at m
  obtain ⟨mZ, m01, m02, m03, m12, m13, m23, mH0, mH1, mH2, mH3, mW, mF1, mF2, mF3⟩ := m
  obtain ⟨E0, E1, E2, E3, G1, G2, G3⟩ := base T h
  obtain ⟨hZ, k01, k02, k03, k12, k13, k23⟩ := h
  have hp : Pos (tl e T) := by
    unfold Pos; rw [mZ, m01, m02, m03, m12, m13, m23]
    exact ⟨hZ, by positivity, by positivity, by positivity, by positivity, by positivity,
      by positivity⟩
  refine ⟨hp, inv7_unique _ hp _ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · rw [mZ, m12, m13, m23, mH0, q_tilt _ _ _ he.le, q_tilt _ _ _ he.le, q_tilt _ _ _ he.le]
    linear_combination e^3 * E0
  · rw [mZ, m02, m03, m23, mH1, q_tilt _ _ _ he.le, q_tilt _ _ _ he.le, q_tilt _ _ _ he.le]
    linear_combination e^3 * E1
  · rw [mZ, m01, m03, m13, mH2, q_tilt _ _ _ he.le, q_tilt _ _ _ he.le, q_tilt _ _ _ he.le]
    linear_combination e^3 * E2
  · rw [mZ, m01, m02, m12, mH3, q_tilt _ _ _ he.le, q_tilt _ _ _ he.le, q_tilt _ _ _ he.le]
    linear_combination e^3 * E3
  · rw [L1, mZ, m01, m02, m03, m12, m13, m23, mW, mF1, mF2, mF3]
    simp only [q_tilt _ _ _ he.le, ll]; rw [L1] at G1
    linear_combination e^4 * G1
  · rw [L2, mZ, m01, m02, m03, m12, m13, m23, mW, mF1, mF2, mF3]
    simp only [q_tilt _ _ _ he.le, ll]; rw [L2] at G2
    linear_combination e^4 * G2
  · rw [L3, mZ, m01, m02, m03, m12, m13, m23, mW, mF1, mF2, mF3]
    simp only [q_tilt _ _ _ he.le, ll]; rw [L3] at G3
    linear_combination e^4 * G3

theorem tl_one (T : Table ℝ) : tl 1 T = T := by
  simp only [tl, one_pow, one_mul]; exact mk_self T

theorem continuous_tl (T : Table ℝ) : Continuous (fun e => tl e T) := by
  rw [continuous_pi_iff]
  intro i
  fin_cases i <;> simp [tl, mk] <;> fun_prop

end KGW.PS
