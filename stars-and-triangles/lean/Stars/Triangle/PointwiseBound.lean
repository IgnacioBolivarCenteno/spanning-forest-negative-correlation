import Stars.Triangle.LowerBound

/-!
# The pointwise bound for the triangle
-/

open Finset Matrix
namespace Stars

/-- The bound from the six squares, in real numbers. -/
theorem bound_core {d F D κ P M δ Q : ℝ} (hd : 0 < d) (hδ : 0 < δ) (h1 : d * F = d ^ 2 * D - κ) (h2 : d * P = -(d * M))
    (h3 : M ^ 2 ≤ δ * Q) : d ^ 2 * ((D - κ / d ^ 2) ^ 2 + P ^ 2 / (d ^ 2 * δ)) ≤ F ^ 2 + Q := by
  have hF : F = d * D - κ / d := by field_simp; linarith
  have hP : P = -M := by
    have := mul_left_cancel₀ hd.ne' (h2.trans (by ring : -(d * M) = d * (-M))); exact this
  have hM : M ^ 2 / δ ≤ Q := by rw [div_le_iff₀ hδ]; linarith
  have e : d ^ 2 * ((D - κ / d ^ 2) ^ 2 + P ^ 2 / (d ^ 2 * δ)) = F ^ 2 + M ^ 2 / δ := by
    rw [hF, hP]; field_simp
  rw [e]; linarith

theorem tri_lower_pf : tri_lower_st := by
  intro s r n hn _
  obtain ⟨S0, h0⟩ : ∃ S, S = 1 + tot (s 0) := ⟨_, rfl⟩
  obtain ⟨S1, h1⟩ : ∃ S, S = 1 + tot (s 1) := ⟨_, rfl⟩
  obtain ⟨S2, h2⟩ : ∃ S, S = 1 + tot (s 2) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ S, S = r 2 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ S, S = r 1 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ S, S = r 0 := ⟨_, rfl⟩
  have x0 : 0 ≤ x := hx ▸ hn.2 2
  have y0 : 0 ≤ y := hy ▸ hn.2 1
  have z0 : 0 ≤ z := hz ▸ hn.2 0
  have hd14 : tri14 s r = dd S0 S1 S2 x y z := by
    simp only [tri14, dd, ← h0, ← h1, ← h2, ← hx, ← hy, ← hz]
  have hd : 0 < dd S0 S1 S2 x y z := hd14 ▸ tri14_pos hn
  obtain ⟨d, ed⟩ : ∃ d, d = dd S0 S1 S2 x y z := ⟨_, rfl⟩
  let be := crs n 2 3
  let t := thj S0 S1 S2 x y z be
  let κ := dot3 t (crs n 0 1)
  let δ := dot3 t be
  have hR : ∀ i, triR s r n i = vec (dR S0 S1 S2 x y z n) i / d := by
    intro i
    have e : ∀ a c, (∑ i, ∑ j, n i a * triG s r i j * n j c) = dR S0 S1 S2 x y z n a c := by
      intro a c
      simp only [Fin.sum_univ_three, triG, dR, ← h0, ← h1, ← h2, ← hx, ← hy, ← hz, Matrix.cons_val]; ring
    fin_cases i <;> simp [triR, vec, e, hd14, ed]
  have hK : triK s r n = κ / d ^ 2 := by
    rw [ed]
    simp only [κ, t, be, thj_dot]
    have hne : dd S0 S1 S2 x y z ≠ 0 := hd.ne'
    rw [eq_div_iff (pow_ne_zero 2 hne)]
    simp only [triK, triTh, Fin.sum_univ_three, hd14, Fin.isValue, Fin.reduceAdd, zero_add]
    obtain ⟨D, eD⟩ : ∃ D, D = dd S0 S1 S2 x y z := ⟨_, rfl⟩
    rw [← eD] at hne ⊢
    simp only [← h0, ← h1, ← h2, ← hx, ← hy, ← hz, triG, Matrix.cons_val]
    field_simp
    rw [eD]
    simp only [dd, b1, b3, b5, crs, Matrix.cons_val]
    ring
  -- the six squares
  have hRT := fun E => RT_eq E s r n S0 S1 S2 x y z h0 h1 h2 hx hy hz
  have hF : ∀ E, d * triF E s r n = d ^ 2 * det4 (E + triR s r n) - κ := by
    intro E
    rw [ed, triF_eq E s r n S0 S1 S2 x y z h0 h1 h2 hx hy hz, ← ed]
    congr 1
    have hd' : d ≠ 0 := by rw [ed]; exact hd.ne'
    simp only [det4, Pi.add_apply, hR]; field_simp
  have hδ : δ = x * b1 S2 y z be ^ 2 + y * z * be 2 ^ 2 + y * b3 S1 x z be ^ 2 + x * z * be 1 ^ 2 + z * b5 S0 x y be ^ 2
      + x * y * be 0 ^ 2 := by
    simp only [δ, t, thj_dot]; ring
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  rcases hδ0.eq_or_lt with hz' | hpos
  · -- `Θ be = 0`
    have zr : ∀ {c b e : ℝ}, 0 ≤ c → c * b ^ 2 ≤ 0 → c * b * e = 0 := by
      intro c b e hc h
      have h' : c * b ^ 2 = 0 := le_antisymm h (by positivity)
      rcases mul_eq_zero.1 h' with h'' | h''
      · rw [h'']; ring
      · rw [pow_eq_zero_iff (by norm_num)] at h''; rw [h'']; ring
    have p1 : 0 ≤ x * b1 S2 y z be ^ 2 := by positivity
    have p2 : 0 ≤ y * z * be 2 ^ 2 := by positivity
    have p3 : 0 ≤ y * b3 S1 x z be ^ 2 := by positivity
    have p4 : 0 ≤ x * z * be 1 ^ 2 := by positivity
    have p5 : 0 ≤ z * b5 S0 x y be ^ 2 := by positivity
    have p6 : 0 ≤ x * y * be 0 ^ 2 := by positivity
    rw [← hz'] at hδ
    have hκ : κ = 0 := by
      simp only [κ, t, thj_dot]
      rw [zr x0 (by linarith), zr (mul_nonneg y0 z0) (by linarith), zr y0 (by linarith), zr (mul_nonneg x0 z0) (by linarith),
        zr z0 (by linarith), zr (mul_nonneg x0 y0) (by linarith)]
      ring
    refine ⟨0, PosSemidef.zero, by rw [hK, hκ]; simp, fun E => ?_⟩
    have h := hF E
    have hd' : d ≠ 0 := by rw [ed]; exact hd.ne'
    have hF' : triF E s r n = d * det4 (E + triR s r n) := by
      rw [hκ, sub_zero, sq, mul_assoc] at h; exact mul_left_cancel₀ hd' h
    rw [sd_zero, hd14, ← ed, hRT E, hF']
    have : 0 ≤ x * (b1 S2 y z (JJ n E) + k1 n) ^ 2 + y * z * (JJ n E 2) ^ 2
      + y * (b3 S1 x z (JJ n E) + k3 n) ^ 2 + x * z * (JJ n E 1) ^ 2 + z * (b5 S0 x y (JJ n E) + k5 n) ^ 2
      + x * y * (JJ n E 0) ^ 2 := by positivity
    linarith [mul_pow d (det4 (E + triR s r n)) 2]
  · refine ⟨(1 / (d ^ 2 * δ)) • vecMulVec (vec (vv n t)) (vec (vv n t)), ?_, ?_, fun E => ?_⟩
    · have : (vecMulVec (vec (vv n t)) (vec (vv n t))).PosSemidef := by simpa using posSemidef_vecMulVec_self_star (vec (vv n t))
      exact this.smul (by rw [ed]; positivity)
    · have hv := det_vv n t
      have hd' : d ≠ 0 := by rw [ed]; exact hd.ne'
      rw [hK]
      change 1 / (d ^ 2 * δ) * (vec (vv n t) 0 * vec (vv n t) 3) - 1 / (d ^ 2 * δ) * (vec (vv n t) 1 * vec (vv n t) 2) = _
      rw [← mul_sub, show vec (vv n t) 0 * vec (vv n t) 3 - vec (vv n t) 1 * vec (vv n t) 2 = δ * κ from hv]
      field_simp
    · have hd' : d ≠ 0 := by rw [ed]; exact hd.ne'
      have hv := det_vv n t
      have e : sd (E + triR s r n) ((1 / (d ^ 2 * δ)) • vecMulVec (vec (vv n t)) (vec (vv n t))) =
          (det4 (E + triR s r n) - κ / d ^ 2) ^ 2 + pol (E + triR s r n) (vec (vv n t)) ^ 2 / (d ^ 2 * δ) := by
        refine Eq.trans ?_ (sd_rank_one (E + triR s r n) (vec (vv n t)) (δ := d ^ 2 * δ) (κ := κ / d ^ 2) (by positivity) ?_)
        · rfl
        · rw [hv]; change δ * κ = d ^ 2 * δ * (κ / d ^ 2); field_simp
      refine le_trans (le_of_eq (congrArg (fun a => tri14 s r ^ 2 * a) e)) ?_
      change tri14 s r ^ 2 * _ ≤ _
      rw [hd14, ← ed, hRT E]
      have hs := tri_shift_pf S0 S1 S2 x y z n
      rw [Fin.sum_univ_three, ← ed] at hs
      refine bound_core (M := x * b1 S2 y z be * (b1 S2 y z (JJ n E) + k1 n) + y * z * be 2 * JJ n E 2
          + y * b3 S1 x z be * (b3 S1 x z (JJ n E) + k3 n) + x * z * be 1 * JJ n E 1
          + z * b5 S0 x y be * (b5 S0 x y (JJ n E) + k5 n) + x * y * be 0 * JJ n E 0) (by rw [ed]; exact hd) hpos (hF E) ?_ ?_
      · rw [pol_vv]
        have e1 : d * dot3 t (JJ n (E + triR s r n)) = dot3 t (JJ n fun i => d * E i + vec (dR S0 S1 S2 x y z n) i) := by
          have : (fun i => d * E i + vec (dR S0 S1 S2 x y z n) i) = fun i => d * (E + triR s r n) i + (0 : Fin 4 → ℝ) i := by
            funext i; simp only [Pi.add_apply, hR, Pi.zero_apply]; field_simp; ring
          rw [this, JJ_lin]
          have : dot3 t (JJ n 0) = 0 := by simp [dot3, JJ, kk, pol]
          rw [this, add_zero]
        have e2 : dot3 t (JJ n (vec (dR S0 S1 S2 x y z n))) = d * (x * b1 S2 y z be * k1 n + y * b3 S1 x z be * k3 n
            + z * b5 S0 x y be * k5 n) := hs.symm
        rw [mul_neg, e1, JJ_lin, e2, thj_dot]; ring
      · rw [hδ]
        exact cauchy_six x0 (mul_nonneg y0 z0) y0 (mul_nonneg x0 z0) z0 (mul_nonneg x0 y0) _ _ _ _ _ _ _ _ _ _ _ _

end Stars
