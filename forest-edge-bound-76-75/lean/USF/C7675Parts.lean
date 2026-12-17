import Mathlib
import USF.C7675Poly

/-! The certificate polynomial at the actual graph quantities: each orientation of `F` and the
complementary-shift term, in closed form. -/

namespace USF.C7675

/-- `half` with its two `i`-dependent factors `c, e` as free variables. -/
def halfX (m R u P Q Xt Yt ht dt c e : ℝ) : ℝ :=
  let d2 := (u - RC 1) * (u - RC 1)
  let D := u + RC 1 - m * (u + RC 3)
  let p1 := RC 2 * m * ((u + RC 1) * (u + RC 1)) - m * m * d2
  let u2 := u * u
  let u3 := u2 * u
  u3 * P * Q - u3 * P * (m * m) * (u + RC 3) * Xt + u2 * P * Q * (RC 1 - RC 2 * m) * ht
    + u2 * P * (m * m) * (u - RC 1) * Xt * ht
    + u3 * Q * (RC 1 - RC 2 * m) * Yt * c + u3 * (m * m) * (u - RC 1) * Xt * Yt * c
    + u3 * Q * Yt * e * (RC 1 - u - RC 8 * m) + RC 4 * u2 * Q * m * D * dt * Yt * e
    + u3 * p1 * Xt * Yt * e - u2 * P * Q * R * (RC 1 + m) * D

lemma half_eq_X (m Z R u P Q Xt Yt ht dt i : ℝ) : half RC m Z R u P Q Xt Yt ht dt i =
    halfX m R u P Q Xt Yt ht dt ((u + RC 1) * RC (1/2) - Z * i * ((u - RC 1) * (u - RC 1)))
      (RC (1/4) - Z * Z * i * ((u - RC 1) * (u - RC 1))) := rfl

lemma halfX_eq (A B z d m R u P Q c e : ℝ) (hA : 0 < A) (hB : 0 < B) (hu : 0 < u) :
    halfX m R u P Q (Q / A) (P / B) (u * z / B) (u * d / A) c e =
      u ^ 2 * P * Q * (u * (B * (A - m ^ 2 * (u + 3)) + ((1 - 2 * m) * A + m ^ 2 * (u - 1)) * (z + c)
        + ((1 - u - 8 * m) * A + 4 * d * m * (u + 1 - m * (u + 3)) + 2 * m * (u + 1) ^ 2
          - m ^ 2 * (u - 1) ^ 2) * e) / (A * B) - R * (1 + m) * (u + 1 - m * (u + 3))) := by
  simp only [halfX, RC]; push_cast; field_simp; ring

/-- The complementary-shift part of `core`. -/
def Gp (v R u P Q Xt Yt ht dt : ℝ) : ℝ :=
  let Hc := u * Q * (RC 2 * v - RC 16) + RC 4 * Q * dt + u * (RC 5 * u + RC 3) * Xt
  let Kc := u * P * (RC 2 * v - RC 16) + RC 4 * P * ht + u * (RC 5 * u + RC 3) * Yt
  let gc := u * P * Q * (v - RC 16) * R + RC 6 * u * u * (Xt * P + Yt * Q)
    + RC 4 * u * (dt * Yt * Q + ht * Xt * P) + RC 8 * dt * ht * P * Q
    + u * u * (RC 2 - RC 2 * u) * Xt * Yt
  let V := (RC 3 * u + RC 1) * v - RC 16 * u
  Hc * Kc - gc * V

lemma coreR_parts (m Z v lam R u a b i j e th : ℝ) : coreR m Z v lam R u a b i j e th =
    RC 0 - (half RC m Z R u ((u + RC 1) * (u + RC 1) - i * ((u - RC 1) * (u - RC 1)))
        ((u + RC 1) * (u + RC 1) - j * ((u - RC 1) * (u - RC 1)))
        (RC 4 * a) (RC 4 * b) (e * (RC 1 - b)) (th * (RC 1 - a)) i
      + half RC m Z R u ((u + RC 1) * (u + RC 1) - j * ((u - RC 1) * (u - RC 1)))
        ((u + RC 1) * (u + RC 1) - i * ((u - RC 1) * (u - RC 1)))
        (RC 4 * b) (RC 4 * a) (th * (RC 1 - a)) (e * (RC 1 - b)) j
      + lam * Gp v R u ((u + RC 1) * (u + RC 1) - i * ((u - RC 1) * (u - RC 1)))
        ((u + RC 1) * (u + RC 1) - j * ((u - RC 1) * (u - RC 1)))
        (RC 4 * a) (RC 4 * b) (e * (RC 1 - b)) (th * (RC 1 - a))) := rfl

lemma Gp_eq (A B z d v R u P Q : ℝ) (hA : 0 < A) (hB : 0 < B) (hu : 0 < u) :
    Gp v R u P Q (Q / A) (P / B) (u * z / B) (u * d / A) =
      u ^ 2 * P * Q / (A * B) * (((2 * v - 16) * A + 4 * d + 5 * u + 3)
        * ((2 * v - 16) * B + 4 * z + 5 * u + 3)
        - ((v - 16) * R * A * B / u + 6 * (A + B) + 4 * (d + z) + 8 * (z * d) + 2 - 2 * u)
          * ((3 * u + 1) * v - 16 * u)) := by
  simp only [Gp, RC]; push_cast; field_simp; ring

lemma pos_aux (u RHS A B R m D n : ℝ) (hu : 0 < u) (hA : 0 < A) (hB : 0 < B) (hD : 0 < D)
    (hm : 0 ≤ m) (h3 : n * (1 + m) * D ≤ RHS) (hlt : R * A * B < n * u) :
    0 < u * RHS / (A * B) - R * (1 + m) * D := by
  have hAB : 0 < A * B := mul_pos hA hB
  have h1 := mul_le_mul_of_nonneg_left h3 hu.le
  have h2 : 0 < (1 + m) * D * (n * u - R * A * B) := mul_pos (mul_pos (by linarith) hD) (by linarith)
  have e : u * (n * (1 + m) * D) - R * (1 + m) * D * (A * B) = (1 + m) * D * (n * u - R * A * B) := by
    ring
  have hnum : 0 < u * RHS - R * (1 + m) * D * (A * B) := by linarith
  have : u * RHS / (A * B) - R * (1 + m) * D = (u * RHS - R * (1 + m) * D * (A * B)) / (A * B) := by
    field_simp
  rw [this]
  exact div_pos hnum hAB

/-- One orientation: (3) at `α = 1/2 + Z (r0 - r1)` makes `half` positive when `ρ > R`. -/
lemma half_pos (A B n z d m Z R u P Q i r0 r1 : ℝ) (hA : 0 < A) (hB : 0 < B) (hu1 : 1 ≤ u)
    (hm0 : 0 ≤ m) (hm1 : m ≤ 7/20) (hP : 0 < P) (hQ : 0 < Q) (hur : u = 1 + r0 + r1)
    (hi : (r0 - r1) ^ 2 = i * (u - 1) ^ 2)
    (h3 : n * (1 + m) * (u + 1 - m * (u + 3)) ≤ B * (A - m ^ 2 * (u + 3))
      + ((1 - 2 * m) * A + m ^ 2 * (u - 1)) * (z + ((u - r0) * (1/2 + Z * (r0 - r1))
          + (1 + r0) * (1 - (1/2 + Z * (r0 - r1)))))
      + ((1 - u - 8 * m) * A + 4 * d * m * (u + 1 - m * (u + 3)) + 2 * m * (u + 1) ^ 2
          - m ^ 2 * (u - 1) ^ 2) * ((1/2 + Z * (r0 - r1)) * (1 - (1/2 + Z * (r0 - r1)))))
    (hlt : R * A * B < n * u) :
    0 < half RC m Z R u P Q (Q / A) (P / B) (u * z / B) (u * d / A) i := by
  have hu : 0 < u := by linarith
  rw [half_eq_X]
  have hc : (u + RC 1) * RC (1/2) - Z * i * ((u - RC 1) * (u - RC 1)) =
      (u - r0) * (1/2 + Z * (r0 - r1)) + (1 + r0) * (1 - (1/2 + Z * (r0 - r1))) := by
    simp only [RC]; push_cast; subst hur; linear_combination Z * hi
  have he : RC (1/4) - Z * Z * i * ((u - RC 1) * (u - RC 1)) =
      (1/2 + Z * (r0 - r1)) * (1 - (1/2 + Z * (r0 - r1))) := by
    simp only [RC]; push_cast; linear_combination Z * Z * hi
  rw [hc, he, halfX_eq A B z d m R u P Q _ _ hA hB hu]
  have hD : 0 < u + 1 - m * (u + 3) := by nlinarith
  exact mul_pos (by positivity) (pos_aux u _ A B R m _ n hu hA hB hD hm0 h3 hlt)

/-- The complementary shift (4), with `W5 ≤ z d` and `X, Y ≥ 0`, makes `Gp` nonnegative when
`ρ > R`. -/
lemma Gp_nonneg (A B n z d v R u P Q W5 X Y : ℝ) (hA : 0 < A) (hB : 0 < B) (hu1 : 1 ≤ u)
    (hv1 : v ≤ 2) (hP : 0 < P) (hQ : 0 < Q) (hW : W5 ≤ z * d) (hX : 0 ≤ X)
    (hY : 0 ≤ Y)
    (h4 : 0 ≤ ((2 * v - 16) * A + 4 * d + 5 * u + 3) * ((2 * v - 16) * B + 4 * z + 5 * u + 3)
      - ((v - 16) * n + 6 * (A + B) + 4 * (d + z) + 8 * W5 - 4 * (X + Y) + 2 - 2 * u)
        * ((3 * u + 1) * v - 16 * u))
    (hlt : R * A * B < n * u) :
    0 ≤ Gp v R u P Q (Q / A) (P / B) (u * z / B) (u * d / A) := by
  have hu : 0 < u := by linarith
  rw [Gp_eq A B z d v R u P Q hA hB hu]
  apply mul_nonneg (by positivity)
  have hV : (3 * u + 1) * v - 16 * u < 0 := by nlinarith
  have hg : (v - 16) * n ≤ (v - 16) * R * A * B / u := by
    have : R * A * B / u < n := by rw [div_lt_iff₀ hu]; linarith
    have : (v - 16) * (R * A * B / u) ≥ (v - 16) * n := by nlinarith
    calc (v - 16) * n ≤ (v - 16) * (R * A * B / u) := this
      _ = (v - 16) * R * A * B / u := by ring
  nlinarith [mul_nonneg (sub_nonneg.2 hg) (neg_nonneg.2 hV.le), mul_nonneg (sub_nonneg.2 hW) (neg_nonneg.2 hV.le),
    mul_nonneg (add_nonneg hX hY) (neg_nonneg.2 hV.le)]

end USF.C7675
