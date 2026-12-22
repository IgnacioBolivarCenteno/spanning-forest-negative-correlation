import ThreeVertices.GluingTheorem

/-! # The key lemma (step 8 of `README.md`) -/

open KGW KGW.PS ForestCorrelations Finset Matrix
open scoped Classical

namespace Three.MergeAux

/-- `I(M)` in entries. -/
def Is (p q k r s o a b c d e f g h i : ℝ) : ℝ :=
  ((q+k)*a^2 + (p+k)*b^2 + (p+q)*c^2 - 2*o*a*b - 2*r*a*c - 2*s*b*c)
  + ((q+k)*d^2 + (p+k)*e^2 + (p+q)*f^2 - 2*o*d*e - 2*r*d*f - 2*s*e*f)
  + ((q+k)*g^2 + (p+k)*h^2 + (p+q)*i^2 - 2*o*g*h - 2*r*g*i - 2*s*h*i)
  - 2*(p*(e*i-f*h) + q*(a*i-c*g) + k*(a*e-b*d) + o*((f*g-d*i)+(c*h-b*i)) + r*((d*h-e*g)+(b*f-c*e)) + s*((b*g-a*h)+(c*d-a*f)))

theorem Is_rank1 (l m n a b c d e f g h i : ℝ) : 0 ≤ Is (l^2) (m^2) (n^2) (l*n) (m*n) (l*m) a b c d e f g h i := by
  by_cases h0 : l^2+m^2+n^2 = 0
  · have hl : l = 0 := by nlinarith [sq_nonneg l, sq_nonneg m, sq_nonneg n]
    have hm : m = 0 := by nlinarith [sq_nonneg l, sq_nonneg m, sq_nonneg n]
    have hn : n = 0 := by nlinarith [sq_nonneg l, sq_nonneg m, sq_nonneg n]
    subst hl hm hn; simp [Is]
  have hp : 0 < l^2+m^2+n^2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
  -- P = M [l]
  obtain ⟨S11, h11⟩ : ∃ x, x = 2*(b*n - c*m) := ⟨_, rfl⟩
  obtain ⟨S22, h22⟩ : ∃ x, x = 2*(f*l - d*n) := ⟨_, rfl⟩
  obtain ⟨S33, h33⟩ : ∃ x, x = 2*(g*m - h*l) := ⟨_, rfl⟩
  obtain ⟨S12, h12⟩ : ∃ x, x = (c*l - a*n) + (e*n - f*m) := ⟨_, rfl⟩
  obtain ⟨S13, h13⟩ : ∃ x, x = (a*m - b*l) + (h*n - i*m) := ⟨_, rfl⟩
  obtain ⟨S23, h23⟩ : ∃ x, x = (d*m - e*l) + (i*l - g*n) := ⟨_, rfl⟩
  have key : 8*(l^2+m^2+n^2)^2 * Is (l^2) (m^2) (n^2) (l*n) (m*n) (l*m) a b c d e f g h i =
      (2*(l^2+m^2+n^2)*S11 - (S11+S22+S33)*(m^2+n^2))^2 + (2*(l^2+m^2+n^2)*S22 - (S11+S22+S33)*(l^2+n^2))^2
      + (2*(l^2+m^2+n^2)*S33 - (S11+S22+S33)*(l^2+m^2))^2 + 2*(2*(l^2+m^2+n^2)*S12 + (S11+S22+S33)*(l*m))^2
      + 2*(2*(l^2+m^2+n^2)*S13 + (S11+S22+S33)*(l*n))^2 + 2*(2*(l^2+m^2+n^2)*S23 + (S11+S22+S33)*(m*n))^2 := by
    subst h11 h22 h33 h12 h13 h23; unfold Is; ring
  have : 0 ≤ 8*(l^2+m^2+n^2)^2 * Is (l^2) (m^2) (n^2) (l*n) (m*n) (l*m) a b c d e f g h i := by
    rw [key]; positivity
  exact nonneg_of_mul_nonneg_right this (by positivity)

theorem Is_nonneg {p q k r s o : ℝ} (hp : 0 < p) (hm : 0 < p*q-o^2)
    (hD : 0 < p*(q*k-s^2) - o*(o*k-s*r) + r*(o*s-q*r)) (a b c d e f g h i : ℝ) :
    0 ≤ Is p q k r s o a b c d e f g h i := by
  have h1 := Is_rank1 p o r a b c d e f g h i
  have h2 := Is_rank1 0 (p*q-o^2) (p*s-o*r) a b c d e f g h i
  have h3 := Is_rank1 0 0 1 a b c d e f g h i
  have key : p*(p*q-o^2) * Is p q k r s o a b c d e f g h i = (p*q-o^2) * Is (p^2) (o^2) (r^2) (p*r) (o*r) (p*o) a b c d e f g h i
     + Is (0^2) ((p*q-o^2)^2) ((p*s-o*r)^2) (0*(p*s-o*r)) ((p*q-o^2)*(p*s-o*r)) (0*(p*q-o^2)) a b c d e f g h i
     + p*(p*(q*k-s^2) - o*(o*k-s*r) + r*(o*s-q*r)) * Is (0^2) (0^2) (1^2) (0*1) (0*1) (0*0) a b c d e f g h i := by
    unfold Is; ring
  have : 0 ≤ p*(p*q-o^2) * Is p q k r s o a b c d e f g h i := by rw [key]; positivity
  exact nonneg_of_mul_nonneg_right this (by positivity)

/-- `Dr * J(Y)` in entries. -/
def Jp (p q k r s o y11 y12 y21 y22 y31 y32 : ℝ) : ℝ :=
  k^2*y31^2 + k^2*y32^2 + 2*k*o*y11*y21 + 2*k*o*y12*y22 - 2*k*o*y31*y32 + k*p*y11^2 + k*p*y12^2 + k*p*y32^2 + k*q*y21^2 + k*q*y22^2 + k*q*y31^2 + 2*k*r*y11*y31 + 2*k*r*y12*y32 + 2*k*s*y21*y31 + 2*k*s*y22*y32 - 4*o^2*y12*y21 - 2*o*p*y11*y12 + 2*o*p*y12*y22 + 2*o*q*y11*y21 - 2*o*q*y21*y22 - 4*o*r*y12*y31 - 4*o*s*y21*y32 + p^2*y12^2 + p*q*y11^2 - 2*p*q*y11*y22 + 2*p*q*y12*y21 + p*q*y22^2 + 2*p*r*y12*y32 - 2*p*s*y11*y32 + 2*p*s*y12*y31 + 2*p*s*y22*y32 + q^2*y21^2 + 2*q*r*y11*y31 + 2*q*r*y21*y32 - 2*q*r*y22*y31 + 2*q*s*y21*y31

def IGp (p q k r s o y11 y12 y21 y22 y31 y32 : ℝ) : ℝ :=
  k*y11^2 + 2*k*y11*y22 + k*y12^2 - 2*k*y12*y21 + k*y21^2 + k*y22^2 + k*y31^2 + k*y32^2 - 2*o*y11*y12 - 2*o*y21*y22 - 2*o*y31*y32 + p*y12^2 + p*y22^2 + p*y32^2 + q*y11^2 + q*y21^2 + q*y31^2 + 2*r*y21*y32 - 2*r*y22*y31 - 2*s*y11*y32 + 2*s*y12*y31

def Q4 (p q k r s o f11 f12 f21 f22 a b : ℝ) : ℝ :=
  (q+k)^2*f11^2 + (p+k)^2*f22^2 - 2*((q+k)*(p+k) - 2*o^2)*f11*f22 - 2*o*(q+k)*f11*(f12+f21) - 2*o*(p+k)*f22*(f12+f21)
   + (q+k)*(p+k)*(f12+f21)^2 - 2*r*(q+k)*a*f11 + 2*((q+k)*s+2*o*r)*b*f11 - 2*s*(q+k)*a*(f12+f21) - 2*r*(p+k)*b*(f12+f21)
   + 2*(r*(p+k)+2*o*s)*a*f22 - 2*s*(p+k)*b*f22 + (p+q)*((q+k)*a^2 - 2*o*a*b + (p+k)*b^2)

theorem Q4_eq (p q k r s o y11 y12 y21 y22 y31 y32 : ℝ) :
    ((p*q-o^2)+(p*k-r^2)+(q*k-s^2)) * Jp p q k r s o y11 y12 y21 y22 y31 y32
      - (p*(q*k-s^2) - o*(o*k-s*r) + r*(o*s-q*r)) * IGp p q k r s o y11 y12 y21 y22 y31 y32 =
    Q4 p q k r s o (p*y11+o*y21+r*y31) (p*y12+o*y22+r*y32) (o*y11+q*y21+s*y31) (o*y12+q*y22+s*y32)
      (r*y11+s*y21+k*y31) (r*y12+s*y22+k*y32) := by
  unfold Jp IGp Q4; ring

theorem Q4_nonneg {p q k r s o : ℝ} (hg : 0 < q+k) (hd : 0 < (q+k)*(p+k)-o^2)
    (hS : 0 ≤ (p+q+k)*((p*q-o^2)+(p*k-r^2)+(q*k-s^2)) - (p*(q*k-s^2) - o*(o*k-s*r) + r*(o*s-q*r))) (f11 f12 f21 f22 a b : ℝ) :
    0 ≤ Q4 p q k r s o f11 f12 f21 f22 a b := by
  have h1 : 0 ≤ (q+k)*a^2 - 2*o*a*b + (p+k)*b^2 := by
    have : 0 ≤ (q+k)*((q+k)*a^2 - 2*o*a*b + (p+k)*b^2) := by
      have e : (q+k)*((q+k)*a^2 - 2*o*a*b + (p+k)*b^2) = ((q+k)*a - o*b)^2 + ((q+k)*(p+k)-o^2)*b^2 := by ring
      rw [e]; positivity
    exact nonneg_of_mul_nonneg_right this hg
  have key : (q+k)^2*((q+k)*(p+k)-o^2) * Q4 p q k r s o f11 f12 f21 f22 a b =
      ((q+k)*(p+k)-o^2) * ((q+k)^2*f11 - o*(q+k)*(f12+f21) - ((q+k)*(p+k)-2*o^2)*f22 - (q+k)*r*a + ((q+k)*s+2*o*r)*b)^2
      + ((q+k)*((q+k)*(p+k)-o^2)*(f12+f21) - 2*o*((q+k)*(p+k)-o^2)*f22 - (q+k)*((q+k)*s+o*r)*a
          - (r*((q+k)*(p+k)-2*o^2) - o*s*(q+k))*b)^2
      + (q+k)^2*((p+q+k)*((p*q-o^2)+(p*k-r^2)+(q*k-s^2)) - (p*(q*k-s^2) - o*(o*k-s*r) + r*(o*s-q*r)))
          * ((q+k)*a^2 - 2*o*a*b + (p+k)*b^2) := by
    unfold Q4; ring
  have : 0 ≤ (q+k)^2*((q+k)*(p+k)-o^2) * Q4 p q k r s o f11 f12 f21 f22 a b := by rw [key]; positivity
  exact nonneg_of_mul_nonneg_right this (by positivity)

/-- The bilinear form that belongs to `I`. -/
def Ib (p q k r s o a b c d e f g h i a' b' c' d' e' f' g' h' i' : ℝ) : ℝ :=
  Is p q k r s o (a+a') (b+b') (c+c') (d+d') (e+e') (f+f') (g+g') (h+h') (i+i') - Is p q k r s o a b c d e f g h i
   - Is p q k r s o a' b' c' d' e' f' g' h' i'

theorem Is_add_mul (E p q k r s o a b c d e f g h i a' b' c' d' e' f' g' h' i' : ℝ) :
    Is p q k r s o (E*a+a') (E*b+b') (E*c+c') (E*d+d') (E*e+e') (E*f+f') (E*g+g') (E*h+h') (E*i+i') =
      E^2 * Is p q k r s o a b c d e f g h i + E * Ib p q k r s o a b c d e f g h i a' b' c' d' e' f' g' h' i'
       + Is p q k r s o a' b' c' d' e' f' g' h' i' := by
  unfold Ib Is; ring

theorem Is_Ns (p q k r s o y11 y12 y21 y22 y31 y32 : ℝ) :
    Is p q k r s o (k*y11 + k*y22 + o*y12 - q*y11 + s*y32) (k*y12 - k*y21 + o*y22 - q*y21 - r*y32)
      (-k*y31 + o*y32 - q*y31 + r*y22 - s*y12) (-k*y12 + k*y21 + o*y11 - p*y12 - s*y31)
      (k*y11 + k*y22 + o*y21 - p*y22 + r*y31) (-k*y32 + o*y31 - p*y32 - r*y21 + s*y11)
      (-o*y32 + q*y31 - r*y11 - r*y22 + s*y12 - s*y21) (-o*y31 + p*y32 - r*y12 + r*y21 - s*y11 - s*y22)
      (o*y12 + o*y21 - p*y22 - q*y11 + r*y31 + s*y32) =
    ((p*q-o^2)+(p*k-r^2)+(q*k-s^2)) * IGp p q k r s o y11 y12 y21 y22 y31 y32 := by
  unfold Is IGp; ring

theorem Ib_Ns (p q k r s o a b c d e f g h y11 y12 y21 y22 y31 y32 : ℝ) :
    Ib p q k r s o a b c d e f g h 0 (k*y11 + k*y22 + o*y12 - q*y11 + s*y32) (k*y12 - k*y21 + o*y22 - q*y21 - r*y32)
      (-k*y31 + o*y32 - q*y31 + r*y22 - s*y12) (-k*y12 + k*y21 + o*y11 - p*y12 - s*y31)
      (k*y11 + k*y22 + o*y21 - p*y22 + r*y31) (-k*y32 + o*y31 - p*y32 - r*y21 + s*y11)
      (-o*y32 + q*y31 - r*y11 - r*y22 + s*y12 - s*y21) (-o*y31 + p*y32 - r*y12 + r*y21 - s*y11 - s*y22)
      (o*y12 + o*y21 - p*y22 - q*y11 + r*y31 + s*y32) =
    2 * ((p*q-o^2)+(p*k-r^2)+(q*k-s^2)) * (a*y22 - b*y21 - c*y31 - d*y12 + e*y11 - f*y32) := by
  unfold Ib Is; ring

theorem key_scalar {p q k r s o : ℝ} (hp : 0 < p) (hq : 0 < q) (hk : 0 < k) (h1 : 0 < p*q-o^2) (h2 : 0 < p*k-r^2)
    (h3 : 0 < q*k-s^2) (hD : 0 < p*(q*k-s^2) - o*(o*k-s*r) + r*(o*s-q*r)) (a b c d e f g h y11 y12 y21 y22 y31 y32 : ℝ) :
    0 ≤ (p*(q*k-s^2) - o*(o*k-s*r) + r*(o*s-q*r)) * (Is p q k r s o a b c d e f g h 0
        + 2 * (a*y22 - b*y21 - c*y31 - d*y12 + e*y11 - f*y32)) + Jp p q k r s o y11 y12 y21 y22 y31 y32 := by
  have hd : 0 < (q+k)*(p+k)-o^2 := by nlinarith [mul_pos hp hk, mul_pos hq hk, mul_pos hk hk]
  have hS : 0 ≤ (p+q+k)*((p*q-o^2)+(p*k-r^2)+(q*k-s^2)) - (p*(q*k-s^2) - o*(o*k-s*r) + r*(o*s-q*r)) := by
    have e : (p+q+k)*((p*q-o^2)+(p*k-r^2)+(q*k-s^2)) - (p*(q*k-s^2) - o*(o*k-s*r) + r*(o*s-q*r))
      = p*((p*q-o^2)+(p*k-r^2)) + (q+k)*((p*q-o^2)+(p*k-r^2)+(q*k-s^2)) + o*(o*k-s*r) - r*(o*s-q*r) := by ring
    have e2 : 0 ≤ k*(o*(o*k-s*r) - r*(o*s-q*r)) := by
      have : k*(o*(o*k-s*r) - r*(o*s-q*r)) = (o*k-s*r)^2 + r^2*(q*k-s^2) := by ring
      rw [this]; positivity
    have e3 := nonneg_of_mul_nonneg_right e2 hk
    have e4 : 0 ≤ p*((p*q-o^2)+(p*k-r^2)) + (q+k)*((p*q-o^2)+(p*k-r^2)+(q*k-s^2)) := by positivity
    rw [e]; linarith
  have hQ := Q4_nonneg (by positivity) hd hS (p*y11+o*y21+r*y31) (p*y12+o*y22+r*y32) (o*y11+q*y21+s*y31) (o*y12+q*y22+s*y32)
      (r*y11+s*y21+k*y31) (r*y12+s*y22+k*y32)
  rw [← Q4_eq] at hQ
  have hI := Is_nonneg (r := r) (s := s) (k := k) hp h1 hD
     (((p*q-o^2)+(p*k-r^2)+(q*k-s^2))*a+(k*y11 + k*y22 + o*y12 - q*y11 + s*y32)) (((p*q-o^2)+(p*k-r^2)+(q*k-s^2))*b+(k*y12 - k*y21 + o*y22 - q*y21 - r*y32))
      (((p*q-o^2)+(p*k-r^2)+(q*k-s^2))*c+(-k*y31 + o*y32 - q*y31 + r*y22 - s*y12)) (((p*q-o^2)+(p*k-r^2)+(q*k-s^2))*d+(-k*y12 + k*y21 + o*y11 - p*y12 - s*y31))
      (((p*q-o^2)+(p*k-r^2)+(q*k-s^2))*e+(k*y11 + k*y22 + o*y21 - p*y22 + r*y31)) (((p*q-o^2)+(p*k-r^2)+(q*k-s^2))*f+(-k*y32 + o*y31 - p*y32 - r*y21 + s*y11))
      (((p*q-o^2)+(p*k-r^2)+(q*k-s^2))*g+(-o*y32 + q*y31 - r*y11 - r*y22 + s*y12 - s*y21)) (((p*q-o^2)+(p*k-r^2)+(q*k-s^2))*h+(-o*y31 + p*y32 - r*y12 + r*y21 - s*y11 - s*y22))
      (((p*q-o^2)+(p*k-r^2)+(q*k-s^2))*0+(o*y12 + o*y21 - p*y22 - q*y11 + r*y31 + s*y32))
  rw [Is_add_mul, Is_Ns, Ib_Ns] at hI
  have hE : 0 < (p*q-o^2)+(p*k-r^2)+(q*k-s^2) := by positivity
  generalize (p*q-o^2)+(p*k-r^2)+(q*k-s^2) = E at *
  generalize p*(q*k-s^2) - o*(o*k-s*r) + r*(o*s-q*r) = D at *
  generalize Is p q k r s o a b c d e f g h 0 = I at *
  generalize Jp p q k r s o y11 y12 y21 y22 y31 y32 = J at *
  generalize IGp p q k r s o y11 y12 y21 y22 y31 y32 = G at *
  generalize a*y22 - b*y21 - c*y31 - d*y12 + e*y11 - f*y32 = m at *
  have : 0 ≤ E^2 * (D*(I+2*m)+J) := by
    have e : E^2 * (D*(I+2*m)+J) = D*(E^2*I + E*(2*E*m) + E*G) + E*(E*J - D*G) := by ring
    rw [e]; positivity
  exact nonneg_of_mul_nonneg_right this (by positivity)

theorem sym3 {M : M3} (h : M.PosDef) : M 1 0 = M 0 1 ∧ M 2 0 = M 0 2 ∧ M 2 1 = M 1 2 := by
  have h := h.isHermitian
  exact ⟨by simpa using h.apply 0 1, by simpa using h.apply 0 2, by simpa using h.apply 1 2⟩

theorem minors3 {M : M3} (h : M.PosDef) : 0 < M 0 0 ∧ 0 < M 1 1 ∧ 0 < M 2 2 ∧ 0 < M 0 0 * M 1 1 - M 0 1^2 ∧
    0 < M 0 0 * M 2 2 - M 0 2^2 ∧ 0 < M 1 1 * M 2 2 - M 1 2^2 ∧
    0 < M 0 0 * (M 1 1 * M 2 2 - M 1 2^2) - M 0 1 * (M 0 1 * M 2 2 - M 1 2 * M 0 2) + M 0 2 * (M 0 1 * M 1 2 - M 1 1 * M 0 2) := by
  obtain ⟨a, b, c⟩ := sym3 h
  have hc := cof_posDef h
  have d0 := hc.diag_pos (i := 0)
  have d1 := hc.diag_pos (i := 1)
  have d2 := hc.diag_pos (i := 2)
  have hd := h.det_pos
  simp [cof, Matrix.adjugate_fin_three] at d0 d1 d2
  rw [Matrix.det_fin_three] at hd
  rw [a] at d2; rw [b] at d1; rw [c] at d0; rw [a, b, c] at hd
  exact ⟨h.diag_pos, h.diag_pos, h.diag_pos, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem key_I_eq (rho N : M3) (h1 : rho 1 0 = rho 0 1) (h2 : rho 2 0 = rho 0 2) (h3 : rho 2 1 = rho 1 2) :
    key_I rho N = Is (rho 0 0) (rho 1 1) (rho 2 2) (rho 0 2) (rho 1 2) (rho 0 1) (N 0 0) (N 0 1) (N 0 2) (N 1 0) (N 1 1) (N 1 2)
      (N 2 0) (N 2 1) (N 2 2) := by
  simp only [key_I, S2of, ip, cof, Matrix.adjugate_fin_three, Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Is, h1, h2, h3]
  simp
  ring

theorem key_J_eq (rho Y : M3) (h1 : rho 1 0 = rho 0 1) (h2 : rho 2 0 = rho 0 2) (h3 : rho 2 1 = rho 1 2) (hY : ∀ i, Y i 2 = 0) :
    key_J rho Y = Jp (rho 0 0) (rho 1 1) (rho 2 2) (rho 0 2) (rho 1 2) (rho 0 1) (Y 0 0) (Y 0 1) (Y 1 0) (Y 1 1) (Y 2 0) (Y 2 1) / rho.det := by
  unfold key_J
  congr 1
  simp only [S2of, ip, cof, Matrix.adjugate_fin_three, Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Jp, h1, h2, h3, hY]
  simp
  ring

theorem key_proof : key_st := by
  intro rho N Y hrho hN hY
  obtain ⟨a, b, c⟩ := sym3 hrho
  obtain ⟨m0, m1, m2, m3, m4, m5, m6⟩ := minors3 hrho
  have hs := key_scalar (o := rho 0 1) (r := rho 0 2) (s := rho 1 2) m0 m1 m2 m3 m4 m5 m6 (N 0 0) (N 0 1) (N 0 2) (N 1 0) (N 1 1) (N 1 2)
      (N 2 0) (N 2 1) (Y 0 0) (Y 0 1) (Y 1 0) (Y 1 1) (Y 2 0) (Y 2 1)
  have hd : rho.det = rho 0 0 * (rho 1 1 * rho 2 2 - rho 1 2^2) - rho 0 1 * (rho 0 1 * rho 2 2 - rho 1 2 * rho 0 2)
      + rho 0 2 * (rho 0 1 * rho 1 2 - rho 1 1 * rho 0 2) := by
    rw [Matrix.det_fin_three, a, b, c]; ring
  have hdp := hrho.det_pos
  rw [← hd] at hs
  unfold KK
  rw [key_I_eq rho N a b c, key_J_eq rho Y a b c hY, hN]
  have ht : N.trace * Y.trace - (N * Y).trace = N 0 0*Y 1 1 - N 0 1*Y 1 0 - N 0 2*Y 2 0 - N 1 0*Y 0 1 + N 1 1*Y 0 0 - N 1 2*Y 2 1 := by
    simp only [Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three, hN, hY]; ring
  rw [ht]
  have := div_nonneg hs hdp.le
  rw [add_div, mul_div_cancel_left₀ _ hdp.ne'] at this
  exact this

end Three.MergeAux
