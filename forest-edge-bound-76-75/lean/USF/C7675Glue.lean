import Mathlib
import USF.C7675Leaf
import USF.C7675Parts

/-! The 76/75 bound from the certificate, assuming the tree check `chk cert 0 box0 = true`
(proved by the kernel, leaf by leaf, in `USF.Const7675`). -/

namespace USF.C7675

def cert : Cert :=
  (.node (.node (.node (.node (.leaf 4 25 0 0) (.leaf 7 20 0 0)) (.node (.leaf 10 25 0 0) (.node (.leaf 7 25 0 0) (.node (.node (.node (.leaf 8 25 0 0) (.leaf 9 40 25 14)) (.leaf 8 40 75 19)) (.leaf 8 35 100 21))))) (.node (.node (.leaf 10 25 0 0) (.node (.node (.leaf 5 20 0 0) (.node (.node (.leaf 7 40 25 19) (.leaf 8 35 75 19)) (.leaf 8 40 75 19))) (.leaf 8 35 100 21))) (.node (.node (.node (.node (.leaf 5 25 0 0) (.node (.leaf 8 50 25 25) (.leaf 9 45 75 26))) (.leaf 6 50 125 52)) (.node (.leaf 6 50 125 52) (.leaf 8 50 200 74))) (.node (.node (.node (.node (.node (.node (.node (.leaf 8 45 25 22) (.leaf 9 45 50 23)) (.node (.leaf 9 40 50 18) (.node (.leaf 9 40 50 18) (.node (.leaf 9 50 75 27) (.node (.leaf 9 45 75 25) (.leaf 10 40 75 21)))))) (.node (.leaf 9 50 75 28) (.node (.leaf 9 40 75 23) (.leaf 11 45 75 19)))) (.node (.node (.leaf 9 50 75 28) (.node (.node (.leaf 9 40 75 22) (.leaf 11 40 75 18)) (.leaf 10 40 100 25))) (.node (.leaf 10 50 100 32) (.node (.node (.leaf 11 40 100 21) (.leaf 11 40 125 23)) (.leaf 12 35 125 18))))) (.node (.node (.node (.node (.leaf 9 40 50 18) (.node (.leaf 9 40 50 18) (.node (.leaf 10 40 75 21) (.leaf 10 40 75 19)))) (.leaf 10 35 75 17)) (.node (.node (.leaf 10 35 75 16) (.node (.node (.leaf 11 40 75 18) (.leaf 11 35 100 18)) (.leaf 11 35 100 18))) (.leaf 11 35 100 15))) (.node (.node (.node (.node (.leaf 9 40 75 22) (.node (.leaf 11 40 75 18) (.leaf 11 35 100 18))) (.leaf 11 35 100 18)) (.leaf 11 35 100 15)) (.node (.node (.node (.node (.node (.leaf 11 40 100 20) (.leaf 11 40 100 22)) (.leaf 12 35 100 16)) (.leaf 11 40 125 23)) (.leaf 12 35 125 19)) (.node (.leaf 12 35 100 14) (.leaf 12 35 125 18)))))) (.leaf 13 30 150 12)) (.node (.leaf 13 30 150 12) (.leaf 16 35 200 12)))))) (.node (.node (.leaf 6 20 0 0) (.leaf 9 25 125 8)) (.node (.leaf 9 25 125 8) (.node (.node (.node (.node (.node (.leaf 11 30 75 10) (.node (.leaf 10 30 125 20) (.leaf 12 25 125 9))) (.leaf 11 20 0 0)) (.leaf 14 25 0 0)) (.node (.leaf 14 25 0 0) (.leaf 16 25 0 0))) (.leaf 12 20 0 0)))))


lemma good_of_cert (hc : chk cert 0 box0 = true) (u a b : ℝ) (hu1 : 1 ≤ u) (hu3 : u ≤ 3)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : Good u a b :=
  chk_sound cert 0 box0 hc u a b (by
    simp only [Box.mem, box0]; push_cast; exact ⟨hu1, hu3, ha0, ha1, hb0, hb1⟩)

lemma RC_lit (q : ℚ) : RC q = (q : ℝ) := rfl

/-- Weight of the orientation-specific parameter: `i = (r0 - r1)^2 / (u - 1)^2`. -/
lemma ratio_facts (u r0 r1 : ℝ) (hr0 : 0 ≤ r0) (hr1 : 0 ≤ r1) (hur : u = 1 + r0 + r1) :
    (r0 - r1) ^ 2 = (r0 - r1) ^ 2 / (u - 1) ^ 2 * (u - 1) ^ 2 ∧
      0 ≤ (r0 - r1) ^ 2 / (u - 1) ^ 2 ∧ (r0 - r1) ^ 2 / (u - 1) ^ 2 ≤ 1 := by
  rcases eq_or_ne (u - 1) 0 with h | h
  · have h0 : r0 = 0 := by linarith
    have h1 : r1 = 0 := by linarith
    subst h0 h1
    simp [h]
  · refine ⟨by field_simp, by positivity, ?_⟩
    apply div_le_one_of_le₀ _ (by positivity)
    have : u - 1 = r0 + r1 := by linarith
    rw [this]; nlinarith [mul_nonneg hr0 hr1]

/-- `a = P/(4A)`-type parameters and their pair-weight companions lie in `[0, 1]`. -/
lemma frac_facts (A P u z : ℝ) (hu : 0 < u) (hz : 0 ≤ z) (hP : 0 < P) (hA : u * z + P / 4 ≤ A) :
    0 ≤ P / (4 * A) ∧ P / (4 * A) ≤ 1 ∧
    u * z / (A * (1 - P / (4 * A))) * (1 - P / (4 * A)) = u * z / A ∧
    0 ≤ u * z / (A * (1 - P / (4 * A))) ∧ u * z / (A * (1 - P / (4 * A))) ≤ 1 := by
  have hA0 : 0 < A := by nlinarith [mul_nonneg hu.le hz]
  have e1 : A * (1 - P / (4 * A)) = A - P / 4 := by field_simp
  have hgap : u * z ≤ A - P / 4 := by linarith
  have huz : 0 ≤ u * z := mul_nonneg hu.le hz
  refine ⟨by positivity, by rw [div_le_one (by positivity)]; nlinarith [mul_nonneg hu.le hz], ?_, ?_, ?_⟩
  · rcases eq_or_ne (1 - P / (4 * A)) 0 with h | h
    · have hz0 : u * z = 0 := by
        have : A - P / 4 = 0 := by rw [← e1, h, mul_zero]
        nlinarith [mul_nonneg hu.le hz]
      rw [h, hz0]; simp
    · have hc : A * 4 - P ≠ 0 := by
        intro hh; apply h; field_simp; linarith
      field_simp
  · rw [e1]; apply div_nonneg huz; linarith
  · rw [e1]
    rcases eq_or_lt_of_le (show 0 ≤ A - P / 4 by linarith [huz]) with h | h
    · rw [← h, div_zero]; norm_num
    · rw [div_le_one h]; exact hgap

lemma bound_of_cert (hc : chk cert 0 box0 = true) (n A B u z d r0 r1 s0 s1 W5 X Y : ℝ)
    (_hn : 0 ≤ n) (hz : 0 ≤ z) (hd : 0 ≤ d) (hr0 : 0 ≤ r0) (hr1 : 0 ≤ r1) (hs0 : 0 ≤ s0)
    (hs1 : 0 ≤ s1) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hur : u = 1 + r0 + r1) (hus : u = 1 + s0 + s1)
    (hB : u * z + (1 + r0) * (1 + r1) ≤ B) (hA : u * d + (1 + s0) * (1 + s1) ≤ A)
    (h3 : ∀ m α : ℝ, 0 ≤ m → m ≤ 7/20 → 0 ≤ α → α ≤ 1 →
      n * (1 + m) * (u + 1 - m * (u + 3)) ≤ B * (A - m ^ 2 * (u + 3))
        + ((1 - 2 * m) * A + m ^ 2 * (u - 1)) * (z + ((u - r0) * α + (1 + r0) * (1 - α)))
        + ((1 - u - 8 * m) * A + 4 * d * m * (u + 1 - m * (u + 3)) + 2 * m * (u + 1) ^ 2
            - m ^ 2 * (u - 1) ^ 2) * (α * (1 - α)))
    (h3' : ∀ m α : ℝ, 0 ≤ m → m ≤ 7/20 → 0 ≤ α → α ≤ 1 →
      n * (1 + m) * (u + 1 - m * (u + 3)) ≤ A * (B - m ^ 2 * (u + 3))
        + ((1 - 2 * m) * B + m ^ 2 * (u - 1)) * (d + ((u - s0) * α + (1 + s0) * (1 - α)))
        + ((1 - u - 8 * m) * B + 4 * z * m * (u + 1 - m * (u + 3)) + 2 * m * (u + 1) ^ 2
            - m ^ 2 * (u - 1) ^ 2) * (α * (1 - α)))
    (h4 : ∀ v : ℝ, 0 ≤ v → v ≤ 2 →
      0 ≤ ((2 * v - 16) * A + 4 * d + 5 * u + 3) * ((2 * v - 16) * B + 4 * z + 5 * u + 3)
        - ((v - 16) * n + 6 * (A + B) + 4 * (d + z) + 8 * W5 - 4 * (X + Y) + 2 - 2 * u)
          * ((3 * u + 1) * v - 16 * u))
    (hW : W5 ≤ z * d)
    (h41 : 3 ≤ u → 4 * u * (u ^ 2 + u + 1) * (n * u - A * B) ≤ (u - 1) * (n * u)) :
    n * u ≤ 76 / 75 * A * B := by
  by_contra hcon
  push Not at hcon
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hA1 : 1 ≤ A := by nlinarith [mul_nonneg hu0.le hd, mul_nonneg hs0 hs1]
  have hB1 : 1 ≤ B := by nlinarith [mul_nonneg hu0.le hz, mul_nonneg hr0 hr1]
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hAB : 0 < A * B := mul_pos hA0 hB0
  rcases le_or_gt 3 u with hu3 | hu3
  · -- Prop. 4.1 of the paper (a hypothesis here) covers `u ≥ 3`.
    have h := h41 hu3
    have hw : 0 < n * u := by linarith
    have hK : 0 < 4 * u * (u ^ 2 + u + 1) - 76 * (u - 1) := by nlinarith
    have hKp : 0 < 4 * u * (u ^ 2 + u + 1) := by positivity
    have hlt : A * B < 75 / 76 * (n * u) := by linarith
    have h2 := mul_lt_mul_of_pos_left hlt hKp
    nlinarith [mul_pos hK hw]
  -- `1 ≤ u < 3`: the certificate.
  obtain ⟨hi, hi0, hi1⟩ := ratio_facts u r0 r1 hr0 hr1 hur
  obtain ⟨hj, hj0, hj1⟩ := ratio_facts u s0 s1 hs0 hs1 hus
  generalize (r0 - r1) ^ 2 / (u - 1) ^ 2 = i at hi hi0 hi1
  generalize (s0 - s1) ^ 2 / (u - 1) ^ 2 = j at hj hj0 hj1
  have hPv : (u + 1) * (u + 1) - i * ((u - 1) * (u - 1)) = 4 * ((1 + r0) * (1 + r1)) := by
    subst hur; linear_combination hi
  have hQv : (u + 1) * (u + 1) - j * ((u - 1) * (u - 1)) = 4 * ((1 + s0) * (1 + s1)) := by
    subst hus; linear_combination hj
  generalize hPd : (u + 1) * (u + 1) - i * ((u - 1) * (u - 1)) = P at hPv
  generalize hQd : (u + 1) * (u + 1) - j * ((u - 1) * (u - 1)) = Q at hQv
  have hP : 0 < P := by rw [hPv]; positivity
  have hQ : 0 < Q := by rw [hQv]; positivity
  obtain ⟨ha0, ha1, hθe, hθ0, hθ1⟩ := frac_facts A Q u d hu0 hd hQ (by rw [hQv]; linarith)
  obtain ⟨hb0, hb1, hηe, hη0, hη1⟩ := frac_facts B P u z hu0 hz hP (by rw [hPv]; linarith)
  obtain ⟨m, Z, v, lam, hm0, hm1, hZ0, hZ1, hv0, hv1, hl0, hgood⟩ :=
    good_of_cert hc u (Q / (4 * A)) (P / (4 * B)) hu1 hu3.le ha0 ha1 hb0 hb1
  have hcore := hgood i j _ _ hi0 hi1 hj0 hj1 hη0 hη1 hθ0 hθ1
  have h4a : (4 : ℝ) * (Q / (4 * A)) = Q / A := by field_simp
  have h4b : (4 : ℝ) * (P / (4 * B)) = P / B := by field_simp
  generalize Q / (4 * A) = a at hcore hθe h4a
  generalize P / (4 * B) = b at hcore hηe h4b
  rw [coreR_parts] at hcore
  simp only [RC_lit, Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat] at hcore
  rw [hPd, hQd, h4a, h4b, hηe, hθe] at hcore
  have hα : 0 ≤ 1/2 + Z * (r0 - r1) ∧ 1/2 + Z * (r0 - r1) ≤ 1 := by
    have t1 := mul_le_mul_of_nonneg_left (show r0 - r1 ≤ u - 1 by linarith) hZ0
    have t2 := mul_le_mul_of_nonneg_left (show r1 - r0 ≤ u - 1 by linarith) hZ0
    have t3 : Z * (r1 - r0) = -(Z * (r0 - r1)) := by ring
    constructor <;> linarith
  have hα' : 0 ≤ 1/2 + Z * (s0 - s1) ∧ 1/2 + Z * (s0 - s1) ≤ 1 := by
    have t1 := mul_le_mul_of_nonneg_left (show s0 - s1 ≤ u - 1 by linarith) hZ0
    have t2 := mul_le_mul_of_nonneg_left (show s1 - s0 ≤ u - 1 by linarith) hZ0
    have t3 : Z * (s1 - s0) = -(Z * (s0 - s1)) := by ring
    constructor <;> linarith
  have k1 := half_pos A B n z d m Z (76/75) u P Q i r0 r1 hA0 hB0 hu1 hm0 hm1 hP hQ hur hi
    (h3 m _ hm0 hm1 hα.1 hα.2) hcon
  have k2 := half_pos B A n d z m Z (76/75) u Q P j s0 s1 hB0 hA0 hu1 hm0 hm1 hQ hP hus hj
    (h3' m _ hm0 hm1 hα'.1 hα'.2) (by linarith [show 76/75 * B * A = 76/75 * A * B by ring])
  have k3 := Gp_nonneg A B n z d v (76/75) u P Q W5 X Y hA0 hB0 hu1 hv1 hP hQ hW hX hY
    (h4 v hv0 hv1) hcon
  linarith [mul_nonneg hl0 k3]

end USF.C7675
