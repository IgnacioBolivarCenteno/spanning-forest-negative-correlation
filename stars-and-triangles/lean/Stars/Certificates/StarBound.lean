import Stars.Certificates.Nonnegative
import Stars.StarFormula.DegreeTwo

/-!
# The pointwise bound for stars

For a positive semidefinite 4 x 4 matrix `Om` the value `Psi0 N 1 Om` is at least `sd` at a shift of `N`, with a matrix `L` of
rank at most one.
-/

open Finset Matrix
namespace Stars

/-- The trace of a product of two positive semidefinite 2 x 2 matrices. -/
theorem trace_two {a b c x y z : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : b ^ 2 ≤ a * c) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hy : y ^ 2 ≤ x * z) : 0 ≤ a * x + 2 * b * y + c * z := by
  have h1 : (2 * (b * y)) ^ 2 ≤ (a * x + c * z) ^ 2 := by
    have : b ^ 2 * y ^ 2 ≤ (a * c) * (x * z) := mul_le_mul hb hy (sq_nonneg _) (mul_nonneg ha hc)
    nlinarith [sq_nonneg (a * x - c * z)]
  have h2 := abs_le_of_sq_le_sq h1 (by positivity)
  have h3 := neg_le_of_abs_le h2
  linarith

/-- `tr (S M C Mᵀ)` is nonnegative. -/
theorem trace_MCM {a b c p q r : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : b ^ 2 ≤ a * c) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hq : q ^ 2 ≤ p * r) (N : Fin 4 → ℝ) :
    0 ≤ a * (N 3 ^ 2 * p - N 2 * N 3 * (q + q) + N 2 ^ 2 * r)
      + 2 * b * (-(N 1 * N 3 * p) + N 0 * N 3 * q + N 1 * N 2 * q - N 0 * N 2 * r)
      + c * (N 1 ^ 2 * p - N 0 * N 1 * (q + q) + N 0 ^ 2 * r) := by
  have key : ∀ s t : ℝ, 0 ≤ p * s ^ 2 + 2 * q * s * t + r * t ^ 2 := by
    intro s t
    have := trace_two hp hr hq (sq_nonneg s) (sq_nonneg t) (y := s * t) (by nlinarith)
    linarith
  refine trace_two ha hc hb ?_ ?_ ?_
  · have := key (N 3) (-N 2); nlinarith
  · have := key (N 1) (-N 0); nlinarith
  · have h : 0 ≤ (p * r - q ^ 2) * (N 0 * N 3 - N 1 * N 2) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    nlinarith

theorem sd_zero (w : Fin 4 → ℝ) : sd w (0 : Matrix (Fin 4) (Fin 4) ℝ) = det4 w ^ 2 := by
  have h : ∀ i j, (0 : Matrix (Fin 4) (Fin 4) ℝ) i j = 0 := fun _ _ => rfl
  simp only [sd, sdet, det4, h]; ring

theorem lower_pf : lower_st := by
  intro Om hO
  have sy : ∀ i j, Om j i = Om i j := fun i j => by simpa using hO.1.apply i j
  have h0 : 0 ≤ Om 0 0 := hO.diag_nonneg
  have h1 : 0 ≤ Om 1 1 := hO.diag_nonneg
  have h2 : 0 ≤ Om 2 2 := hO.diag_nonneg
  have h3 : 0 ≤ Om 3 3 := hO.diag_nonneg
  have form : ∀ a b c d : ℝ, 0 ≤ Om 0 0 * a ^ 2 + Om 1 1 * b ^ 2 + Om 2 2 * c ^ 2 + Om 3 3 * d ^ 2 + 2 * Om 0 1 * a * b
      + 2 * Om 0 2 * a * c + 2 * Om 0 3 * a * d + 2 * Om 1 2 * b * c + 2 * Om 1 3 * b * d + 2 * Om 2 3 * c * d := by
    intro a b c d
    have h := form_nonneg hO ![a, b, c, d]
    simp only [Fin.sum_univ_four, Matrix.cons_val, sy 0 1, sy 0 2, sy 0 3, sy 1 2, sy 1 3, sy 2 3] at h
    linarith
  have hq : Om 2 3 ^ 2 ≤ Om 2 2 * Om 3 3 := sq_le_of_form fun s t => by have := form 0 0 s t; linarith
  -- names
  obtain ⟨y0, e0⟩ : ∃ y, y = Om 0 2 := ⟨_, rfl⟩
  obtain ⟨y1, e1⟩ : ∃ y, y = Om 0 3 := ⟨_, rfl⟩
  obtain ⟨y2, e2⟩ : ∃ y, y = Om 1 2 := ⟨_, rfl⟩
  obtain ⟨y3, e3⟩ : ∃ y, y = Om 1 3 := ⟨_, rfl⟩
  obtain ⟨p, ep⟩ : ∃ y, y = Om 2 2 := ⟨_, rfl⟩
  obtain ⟨q, eq⟩ : ∃ y, y = Om 2 3 := ⟨_, rfl⟩
  obtain ⟨r, er⟩ : ∃ y, y = Om 3 3 := ⟨_, rfl⟩
  obtain ⟨a0, ea⟩ : ∃ y, y = Om 0 0 := ⟨_, rfl⟩
  obtain ⟨a1, eb⟩ : ∃ y, y = Om 0 1 := ⟨_, rfl⟩
  obtain ⟨a2, ec⟩ : ∃ y, y = Om 1 1 := ⟨_, rfl⟩
  have psi : ∀ N, Psi0 N 1 Om = det4 N ^ 2 + 2 * det4 N * (N 3 * y0 - N 2 * y1 - N 1 * y2 + N 0 * y3)
      + 2 * det4 N * (y0 * y3 - y1 * y2) + (a0 * (N 3 ^ 2 * p - N 2 * N 3 * (q + q) + N 2 ^ 2 * r)
      + 2 * a1 * (-(N 1 * N 3 * p) + N 0 * N 3 * q + N 1 * N 2 * q - N 0 * N 2 * r)
      + a2 * (N 1 ^ 2 * p - N 0 * N 1 * (q + q) + N 0 ^ 2 * r)) := by
    intro N
    rw [show Psi0 N 1 Om = _ from Psi0_eq N 1 Om, sy 0 1, sy 2 3, ← e0, ← e1, ← e2, ← e3, ← ep, ← eq, ← er, ← ea, ← eb, ← ec]; ring
  rw [← e0, ← e1, ← e2, ← e3, ← ep, ← eq, ← er, ← ea, ← eb, ← ec] at form
  rw [← ep, ← eq, ← er] at hq
  rw [← ep] at h2; rw [← er] at h3
  simp only [psi, ← e0, ← e1, ← e2, ← e3]
  clear psi sy e0 e1 e2 e3 ep eq er ea eb ec hO h0 h1
  rcases hq.eq_or_lt with hd | hd
  · -- `det C = 0`: then `Y` vanishes on the kernel of `C`
    have k1 : y1 * p = y0 * q := by
      have := sq_le_of_form (a := a0) (b := y1 * p - y0 * q) (c := 0) fun s t => by
        have := form s 0 (-q * t) (p * t); exact this.trans_eq (by linear_combination (-(p * t ^ 2)) * hd)
      nlinarith
    have k2 : y3 * p = y2 * q := by
      have := sq_le_of_form (a := a2) (b := y3 * p - y2 * q) (c := 0) fun s t => by
        have := form 0 s (-q * t) (p * t); exact this.trans_eq (by linear_combination (-(p * t ^ 2)) * hd)
      nlinarith
    have k3 : y0 * r = y1 * q := by
      have := sq_le_of_form (a := a0) (b := y0 * r - y1 * q) (c := 0) fun s t => by
        have := form s 0 (r * t) (-q * t); exact this.trans_eq (by linear_combination (-(r * t ^ 2)) * hd)
      nlinarith
    have k4 : y2 * r = y3 * q := by
      have := sq_le_of_form (a := a2) (b := y2 * r - y3 * q) (c := 0) fun s t => by
        have := form 0 s (r * t) (-q * t); exact this.trans_eq (by linear_combination (-(r * t ^ 2)) * hd)
      nlinarith
    rcases h2.eq_or_lt with hp0 | hp0
    · rcases h3.eq_or_lt with hr0 | hr0
      · -- `C = 0`
        have z0 : y0 = 0 := by
          have := sq_le_of_form (a := a0) (b := y0) (c := 0) fun s t => by have := form s 0 t 0; rw [← hp0] at this; nlinarith
          nlinarith
        have z1 : y1 = 0 := by
          have := sq_le_of_form (a := a0) (b := y1) (c := 0) fun s t => by have := form s 0 0 t; rw [← hr0] at this; nlinarith
          nlinarith
        have z2 : y2 = 0 := by
          have := sq_le_of_form (a := a2) (b := y2) (c := 0) fun s t => by have := form 0 s t 0; rw [← hp0] at this; nlinarith
          nlinarith
        have z3 : y3 = 0 := by
          have := sq_le_of_form (a := a2) (b := y3) (c := 0) fun s t => by have := form 0 s 0 t; rw [← hr0] at this; nlinarith
          nlinarith
        have zq : q = 0 := by rw [← hp0] at hd; nlinarith
        refine ⟨0, PosSemidef.zero, by simp [z0, z1], fun N => le_of_eq ?_⟩
        rw [sd_zero]; simp only [det4, Pi.add_apply, Matrix.cons_val, z0, z1, z2, z3, zq, ← hp0, ← hr0]; ring
      · obtain ⟨g, hg⟩ : ∃ g, g = q / r := ⟨_, rfl⟩
        have g1 : q = g * r := by rw [hg]; field_simp
        have g0 : y0 = y1 * g := by rw [hg]; field_simp; exact k3
        have g2 : y2 = y3 * g := by rw [hg]; field_simp; exact k4
        have g3 : p = g ^ 2 * r := by
          have : (p - g ^ 2 * r) * r = 0 := by rw [g1] at hd; linarith
          rcases mul_eq_zero.1 this with h | h <;> linarith
        refine ⟨0, PosSemidef.zero, by
          rw [show (0 : Matrix (Fin 4) (Fin 4) ℝ) 0 3 = 0 from rfl, show (0 : Matrix (Fin 4) (Fin 4) ℝ) 1 2 = 0 from rfl,
            g0, g2]; ring, fun N => ?_⟩
        have h := form ((N 3 * g - N 2) * r) ((-N 1 * g + N 0) * r) 0 (-(y1 * (N 3 * g - N 2) + y3 * (-N 1 * g + N 0)))
        rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_left hr0]
        refine h.trans_eq ?_
        rw [sd_zero]; simp only [det4, Pi.add_apply, Matrix.cons_val, g1, g0, g2, g3]; ring
    · obtain ⟨g, hg⟩ : ∃ g, g = q / p := ⟨_, rfl⟩
      have g1 : q = g * p := by rw [hg]; field_simp
      have g0 : y1 = y0 * g := by rw [hg]; field_simp; exact k1
      have g2 : y3 = y2 * g := by rw [hg]; field_simp; exact k2
      have g3 : r = g ^ 2 * p := by
        have : (r - g ^ 2 * p) * p = 0 := by rw [g1] at hd; linarith
        rcases mul_eq_zero.1 this with h | h <;> linarith
      refine ⟨0, PosSemidef.zero, by
          rw [show (0 : Matrix (Fin 4) (Fin 4) ℝ) 0 3 = 0 from rfl, show (0 : Matrix (Fin 4) (Fin 4) ℝ) 1 2 = 0 from rfl,
            g0, g2]; ring, fun N => ?_⟩
      have h := form ((N 3 - N 2 * g) * p) ((-N 1 + N 0 * g) * p) (-(y0 * (N 3 - N 2 * g) + y2 * (-N 1 + N 0 * g))) 0
      rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_left hp0]
      refine h.trans_eq ?_
      rw [sd_zero]; simp only [det4, Pi.add_apply, Matrix.cons_val, g1, g0, g2, g3]; ring
  · have hδ : 0 < p * r - q ^ 2 := by linarith
    set δ := p * r - q ^ 2 with hδ'
    -- the vector
    let v : Fin 4 → ℝ := ![y0 * q - y1 * p, y0 * r - y1 * q, y2 * q - y3 * p, y2 * r - y3 * q]
    have hv : (vecMulVec v v).PosSemidef := by simpa using posSemidef_vecMulVec_self_star v
    -- the Schur complement, times δ
    let s0 := δ * a0 - (y0 * (r * y0 - q * y1) + y1 * (-q * y0 + p * y1))
    let s1 := δ * a1 - (y0 * (r * y2 - q * y3) + y1 * (-q * y2 + p * y3))
    let s2 := δ * a2 - (y2 * (r * y2 - q * y3) + y3 * (-q * y2 + p * y3))
    have hS : ∀ s t : ℝ, 0 ≤ s0 * s ^ 2 + 2 * s1 * s * t + s2 * t ^ 2 := by
      intro s t
      have h := form (δ * s) (δ * t) (-((r * y0 - q * y1) * s + (r * y2 - q * y3) * t))
        (-((-q * y0 + p * y1) * s + (-q * y2 + p * y3) * t))
      have h : 0 ≤ δ * (s0 * s ^ 2 + 2 * s1 * s * t + s2 * t ^ 2) := h.trans_eq (by simp only [s0, s1, s2, hδ']; ring)
      exact (mul_nonneg_iff_of_pos_left hδ).1 h
    have hs0 : 0 ≤ s0 := by have := hS 1 0; linarith
    have hs2 : 0 ≤ s2 := by have := hS 0 1; linarith
    have hs1 : s1 ^ 2 ≤ s0 * s2 := sq_le_of_form hS
    have hL : ∀ i j, ((1 / δ) • vecMulVec v v : Matrix (Fin 4) (Fin 4) ℝ) i j = 1 / δ * (v i * v j) := fun _ _ => rfl
    refine ⟨(1 / δ) • vecMulVec v v, hv.smul (by positivity), ?_, fun N => ?_⟩
    · simp only [hL, v, Matrix.cons_val]
      field_simp; rw [hδ']; ring
    · have h := trace_MCM hs0 hs2 hs1 h2 h3 hd.le N
      rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_left hδ]
      refine h.trans_eq ?_
      simp only [sd, sdet, det4, hL, v, Pi.add_apply, Matrix.cons_val]
      field_simp
      simp only [s0, s1, s2, hδ']
      ring

end Stars
