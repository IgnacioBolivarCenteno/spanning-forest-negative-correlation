import ThreeVertices.TwoVector.Forms

/-!
# The two-vector inequality and its converse (step 6 of `README.md`)

First the normalised case `U = S = 1`, `κ = 1` for triples whose first parts are the basis vectors, then all triples, then
general `U` and `S` through Cholesky factors.
-/

open KGW KGW.PS ForestCorrelations Finset Matrix
open scoped Classical

namespace Three
namespace TwoVectorAux

theorem dot3 (x y : V3) : x ⬝ᵥ y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [dotProduct, Fin.sum_univ_three]

theorem dot_nn (x : V3) : 0 ≤ x ⬝ᵥ x := by
  rw [dot3]; exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

theorem one_row0 : ((1 : M3) 0 : V3) = ![1, 0, 0] := by
  funext k; fin_cases k
  exacts [Matrix.one_apply_eq 0, Matrix.one_apply_ne (by decide), Matrix.one_apply_ne (by decide)]
theorem one_row1 : ((1 : M3) 1 : V3) = ![0, 1, 0] := by
  funext k; fin_cases k
  exacts [Matrix.one_apply_ne (by decide), Matrix.one_apply_eq 1, Matrix.one_apply_ne (by decide)]

theorem star_nonneg3 (x rr : V3) (h : rr ⬝ᵥ rr ≤ 1) : (x ⬝ᵥ rr) ^ 2 ≤ x ⬝ᵥ x := by
  have h1 : (x ⬝ᵥ rr) ^ 2 ≤ (x ⬝ᵥ x) * (rr ⬝ᵥ rr) := by
    have := add_nonneg (add_nonneg (sq_nonneg (x 0 * rr 1 - x 1 * rr 0)) (sq_nonneg (x 0 * rr 2 - x 2 * rr 0)))
      (sq_nonneg (x 1 * rr 2 - x 2 * rr 1))
    simp only [dot3]; linarith
  have h2 := dot_nn x
  nlinarith

/-- Abstract form of the inequality `|F|² ≤ wedge(g₁,g₂)`; `s` is `1 - |R₃|²`, and `ht` is `psi ≥ 0`. -/
theorem csA (om q R1 b rr : V3) (h s : ℝ) (hs : s = 1 - rr ⬝ᵥ rr) (hp : 0 < s)
    (ht : h ^ 2 + s * (R1 ⬝ᵥ R1) + (rr ⬝ᵥ R1) ^ 2 + b ⬝ᵥ b ≤ s) :
    (h - R1 ⬝ᵥ om - b ⬝ᵥ q) ^ 2 ≤ s + om ⬝ᵥ om - (om ⬝ᵥ rr) ^ 2 + s * (q ⬝ᵥ q) := by
  obtain ⟨k, hk⟩ : ∃ k, k = h - R1 ⬝ᵥ om - b ⬝ᵥ q := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = rr ⬝ᵥ R1 := ⟨_, rfl⟩
  have h1 := star_nonneg3 (s • om + k • (s • R1 + c • rr)) rr (by linarith)
  have e1 : (s • om + k • (s • R1 + c • rr)) ⬝ᵥ rr = s * (om ⬝ᵥ rr) + k * c := by
    have : (s • om + k • (s • R1 + c • rr)) ⬝ᵥ rr = s * (om ⬝ᵥ rr) + k * (s * (rr ⬝ᵥ R1) + c * (rr ⬝ᵥ rr)) := by
      simp only [dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [this, ← hc]; rw [show rr ⬝ᵥ rr = 1 - s by linarith]; ring
  have e2 : (s • om + k • (s • R1 + c • rr)) ⬝ᵥ (s • om + k • (s • R1 + c • rr)) =
      s ^ 2 * (om ⬝ᵥ om) + 2 * s * k * (s * (R1 ⬝ᵥ om) + c * (om ⬝ᵥ rr))
        + k ^ 2 * (s ^ 2 * (R1 ⬝ᵥ R1) + 2 * s * c ^ 2 + c ^ 2 * (1 - s)) := by
    have : (s • om + k • (s • R1 + c • rr)) ⬝ᵥ (s • om + k • (s • R1 + c • rr)) =
      s ^ 2 * (om ⬝ᵥ om) + 2 * s * k * (s * (R1 ⬝ᵥ om) + c * (om ⬝ᵥ rr))
        + k ^ 2 * (s ^ 2 * (R1 ⬝ᵥ R1) + 2 * s * c * (rr ⬝ᵥ R1) + c ^ 2 * (rr ⬝ᵥ rr)) := by
      simp only [dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [this, ← hc, show rr ⬝ᵥ rr = 1 - s by linarith]; ring
  have h3 := dot_nn (s • q + k • b)
  have e3 : (s • q + k • b) ⬝ᵥ (s • q + k • b) = s ^ 2 * (q ⬝ᵥ q) + 2 * s * k * (b ⬝ᵥ q) + k ^ 2 * (b ⬝ᵥ b) := by
    simp only [dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [e1, e2] at h1
  rw [e3] at h3
  rw [← hk]
  rw [← hc] at ht
  generalize om ⬝ᵥ om = x1 at *
  generalize om ⬝ᵥ rr = x2 at *
  generalize R1 ⬝ᵥ om = x3 at *
  generalize R1 ⬝ᵥ R1 = x4 at *
  generalize q ⬝ᵥ q = x5 at *
  generalize b ⬝ᵥ q = x6 at *
  generalize b ⬝ᵥ b = x7 at *
  have h4 := mul_nonneg hp.le h3
  have h5 := mul_nonneg hp.le (sq_nonneg (s - k * h))
  have h6 := mul_nonneg (mul_nonneg hp.le (sq_nonneg k)) (sub_nonneg.2 ht)
  have h7 : s ^ 2 * k ^ 2 ≤ s ^ 2 * (s + x1 - x2 ^ 2 + s * x5) := by
    have e : s ^ 2 * (s + x1 - x2 ^ 2 + s * x5) - s ^ 2 * k ^ 2 =
        (s ^ 2 * x1 + 2 * s * k * (s * x3 + c * x2) + k ^ 2 * (s ^ 2 * x4 + 2 * s * c ^ 2 + c ^ 2 * (1 - s))
          - (s * x2 + k * c) ^ 2) + s * (s ^ 2 * x5 + 2 * s * k * x6 + k ^ 2 * x7) + s * (s - k * h) ^ 2
          + s * k ^ 2 * (s - (h ^ 2 + s * x4 + c ^ 2 + x7)) := by
      linear_combination (-2 * s ^ 2 * k) * hk
    linarith
  exact le_of_mul_le_mul_left h7 (by positivity)

/-- The converse of `csA`. -/
theorem csB (R1 b rr : V3) (h s : ℝ) (hs : s = 1 - rr ⬝ᵥ rr)
    (H : ∀ om q : V3, (h - R1 ⬝ᵥ om - b ⬝ᵥ q) ^ 2 ≤ s + om ⬝ᵥ om - (om ⬝ᵥ rr) ^ 2 + s * (q ⬝ᵥ q)) :
    h ^ 2 + s * (R1 ⬝ᵥ R1) + (rr ⬝ᵥ R1) ^ 2 + b ⬝ᵥ b ≤ s := by
  obtain ⟨c, hc⟩ : ∃ c, c = rr ⬝ᵥ R1 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = s * (R1 ⬝ᵥ R1) + c ^ 2 + b ⬝ᵥ b := ⟨_, rfl⟩
  have key : ∀ l : ℝ, (h + l * t) ^ 2 ≤ s + l ^ 2 * (s * t) := by
    intro l
    have h0 := H ((-l) • (s • R1 + c • rr)) ((-l) • b)
    have e1 : R1 ⬝ᵥ ((-l) • (s • R1 + c • rr)) = -l * (s * (R1 ⬝ᵥ R1) + c ^ 2) := by
      have : R1 ⬝ᵥ ((-l) • (s • R1 + c • rr)) = -l * (s * (R1 ⬝ᵥ R1) + c * (rr ⬝ᵥ R1)) := by
        simp only [dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [this, ← hc]; ring
    have e2 : ((-l) • (s • R1 + c • rr)) ⬝ᵥ rr = -l * c := by
      have : ((-l) • (s • R1 + c • rr)) ⬝ᵥ rr = -l * (s * (rr ⬝ᵥ R1) + c * (rr ⬝ᵥ rr)) := by
        simp only [dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [this, ← hc, show rr ⬝ᵥ rr = 1 - s by linarith]; ring
    have e3 : ((-l) • (s • R1 + c • rr)) ⬝ᵥ ((-l) • (s • R1 + c • rr)) =
        l ^ 2 * (s ^ 2 * (R1 ⬝ᵥ R1) + 2 * s * c ^ 2 + c ^ 2 * (1 - s)) := by
      have : ((-l) • (s • R1 + c • rr)) ⬝ᵥ ((-l) • (s • R1 + c • rr)) =
          l ^ 2 * (s ^ 2 * (R1 ⬝ᵥ R1) + 2 * s * c * (rr ⬝ᵥ R1) + c ^ 2 * (rr ⬝ᵥ rr)) := by
        simp only [dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [this, ← hc, show rr ⬝ᵥ rr = 1 - s by linarith]; ring
    have e4 : b ⬝ᵥ ((-l) • b) = -l * (b ⬝ᵥ b) := by rw [dotProduct_smul, smul_eq_mul]
    have e5 : ((-l) • b) ⬝ᵥ ((-l) • b) = l ^ 2 * (b ⬝ᵥ b) := by
      rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
    rw [e1, e2, e3, e4, e5] at h0
    have e6 : h - -l * (s * (R1 ⬝ᵥ R1) + c ^ 2) - -l * (b ⬝ᵥ b) = h + l * t := by rw [ht]; ring
    rw [e6] at h0
    refine h0.trans (le_of_eq ?_)
    rw [ht]; ring
  rw [← hc]
  have h0 : h ^ 2 ≤ s := by have := key 0; simpa using this
  have hs0 : 0 ≤ s := (sq_nonneg h).trans h0
  have ht0 : 0 ≤ t := by
    have := dot_nn R1
    have := dot_nn b
    rw [ht]; positivity
  have goal : h ^ 2 + t ≤ s := by
    have hd := discrim_le_zero (a := s * t - t ^ 2) (b := -(2 * h * t)) (c := s - h ^ 2)
      (fun l => by have := key l; linarith)
    simp only [discrim] at hd
    have h1 : 0 ≤ t * s * (s - t - h ^ 2) := by linarith
    rcases ht0.lt_or_eq with ht1 | ht1
    · rcases hs0.lt_or_eq with hs1 | hs1
      · have := pos_of_mul_pos_right (b := (1:ℝ)) (a := t * s) (by linarith [mul_pos ht1 hs1]) (mul_pos ht1 hs1).le
        have := nonneg_of_mul_nonneg_right h1 (mul_pos ht1 hs1)
        linarith
      · rw [← hs1] at h0 key
        have hh : h = 0 := by
          have := sq_nonneg h
          exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h0 this)
        have := key 1
        rw [hh] at this
        have := pow_pos ht1 2
        linarith
    · linarith
  rw [ht] at goal; linarith

/-! ## The normalised forms -/

def Fv (R : M3) (h : ℝ) (p q : V3) : W6 :=
  (![-(p ⬝ᵥ (crossProduct p q - R 2)), -(q ⬝ᵥ (crossProduct p q - R 2)), h - R 0 ⬝ᵥ p - R 1 ⬝ᵥ q],
    crossProduct p q - R 2)

/-- In normalised form `phi(g₁,g₂,·)` is the scalar product with the vector `F`. -/
theorem phf_F (R : M3) (h : ℝ) (p q : V3) (g : W6) :
    phf 1 R h 1 (![1, 0, 0], p) (![0, 1, 0], q) g = qf 1 1 (Fv R h p q) g := by
  simp only [phf, qf, det3, Fv, Matrix.one_mulVec, cross_apply, dot3, mulVec, Pi.sub_apply, Matrix.cons_val]
  ring

theorem psi_one (R : M3) (h : ℝ) : PsiF 1 1 R h 1 = 1 - (R 0 ⬝ᵥ R 0 + R 1 ⬝ᵥ R 1 + R 2 ⬝ᵥ R 2) + 2 * R.det - h ^ 2 := by
  have : ip 1 (R * 1 * R.transpose) = R 0 ⬝ᵥ R 0 + R 1 ⬝ᵥ R 1 + R 2 ⬝ᵥ R 2 := by
    simp [ip, Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply, dot3]
  rw [PsiF, this, Matrix.det_one]; ring

/-- With this identity `psi ≥ 0` takes the form of the hypothesis `ht` of `csA`. -/
theorem theta_eq (R0 R1 rr : V3) (R : M3) (h0 : R 0 = R0) (h1 : R 1 = R1) (h2 : R 2 = rr) :
    (1 - rr ⬝ᵥ rr) * (R0 ⬝ᵥ R0) + (rr ⬝ᵥ R0) ^ 2 + (R1 - crossProduct rr R0) ⬝ᵥ (R1 - crossProduct rr R0) =
      R0 ⬝ᵥ R0 + R1 ⬝ᵥ R1 - 2 * R.det := by
  rw [Matrix.det_fin_three, h0, h1, h2]
  simp only [dot3, cross_apply, Pi.sub_apply, Matrix.cons_val]; ring

/-- `wedge(g₁,g₂) - |F|²` in terms of `p + q × R₃` and `q`. -/
theorem E_eq (R : M3) (h : ℝ) (p q : V3) :
    wdg 1 1 (![1, 0, 0], p) (![0, 1, 0], q) - qf 1 1 (Fv R h p q) (Fv R h p q) =
      (1 - R 2 ⬝ᵥ R 2) + (p + crossProduct q (R 2)) ⬝ᵥ (p + crossProduct q (R 2))
        - ((p + crossProduct q (R 2)) ⬝ᵥ R 2) ^ 2 + (1 - R 2 ⬝ᵥ R 2) * (q ⬝ᵥ q)
      - (h - R 0 ⬝ᵥ (p + crossProduct q (R 2)) - (R 1 - crossProduct (R 2) (R 0)) ⬝ᵥ q) ^ 2 := by
  have e1 : h - R 0 ⬝ᵥ (p + crossProduct q (R 2)) - (R 1 - crossProduct (R 2) (R 0)) ⬝ᵥ q
      = h - R 0 ⬝ᵥ p - R 1 ⬝ᵥ q := by
    simp only [dot3, cross_apply, Pi.sub_apply, Pi.add_apply, Matrix.cons_val]; ring
  have e2 : (p + crossProduct q (R 2)) ⬝ᵥ R 2 = p ⬝ᵥ R 2 := by
    simp only [dot3, cross_apply, Pi.add_apply, Matrix.cons_val]; ring
  have e3 : p ⬝ᵥ (crossProduct p q - R 2) = - (p ⬝ᵥ R 2) := by
    simp only [dot3, cross_apply, Pi.sub_apply, Matrix.cons_val]; ring
  have e4 : q ⬝ᵥ (crossProduct p q - R 2) = - (q ⬝ᵥ R 2) := by
    simp only [dot3, cross_apply, Pi.sub_apply, Matrix.cons_val]; ring
  have e5 : qf 1 1 (Fv R h p q) (Fv R h p q) = (p ⬝ᵥ R 2) ^ 2 + (q ⬝ᵥ R 2) ^ 2 + (h - R 0 ⬝ᵥ p - R 1 ⬝ᵥ q) ^ 2
      + (crossProduct p q - R 2) ⬝ᵥ (crossProduct p q - R 2) := by
    simp only [qf, Fv, Matrix.one_mulVec, e3, e4]
    rw [dot3 ![_, _, _]]; simp only [Matrix.cons_val]; ring
  have e6 : wdg 1 1 (![1, 0, 0], p) (![0, 1, 0], q) = (1 + p ⬝ᵥ p) * (1 + q ⬝ᵥ q) - (p ⬝ᵥ q) ^ 2 := by
    simp only [wdg, qf, Matrix.one_mulVec, dot3, Matrix.cons_val]; ring
  rw [e1, e2, e5, e6]
  simp only [dot3, cross_apply, Pi.sub_apply, Pi.add_apply, Matrix.cons_val]; ring

theorem pd1 : (1 : M3).PosDef := Matrix.PosDef.one

/-- If `psi ≥ 0`, then `|F|² ≤ wedge(g₁,g₂)` for all `p, q`. -/
theorem stA (R : M3) (h : ℝ) (hs : R 2 ⬝ᵥ R 2 < 1) (hp : 0 ≤ PsiF 1 1 R h 1) (p q : V3) :
    qf 1 1 (Fv R h p q) (Fv R h p q) ≤ wdg 1 1 (![1, 0, 0], p) (![0, 1, 0], q) := by
  have h1 := csA (p + crossProduct q (R 2)) q (R 0) (R 1 - crossProduct (R 2) (R 0)) (R 2) h _ rfl (by linarith) (by
    have := theta_eq (R 0) (R 1) (R 2) R rfl rfl rfl
    rw [psi_one] at hp
    linarith)
  have := E_eq R h p q
  linarith

theorem tvN_base (R : M3) (h : ℝ) (hs : R 2 ⬝ᵥ R 2 < 1) (hp : 0 ≤ PsiF 1 1 R h 1) (p q : V3) (g : W6) :
    phf 1 R h 1 (![1, 0, 0], p) (![0, 1, 0], q) g ^ 2 ≤ gram3 1 1 (![1, 0, 0], p) (![0, 1, 0], q) g := by
  refine gram_core pd1 pd1 (fun g => ?_) g
  rw [phf_F]
  have h1 := wdg_nonneg pd1 pd1 (Fv R h p q) g
  have h2 := mul_le_mul_of_nonneg_right (stA R h hs hp p q) (qf_nonneg pd1 pd1 g)
  simp only [wdg] at h1 h2 ⊢
  linarith

theorem conv_N (R : M3) (h : ℝ) (H : ∀ g₁ g₂ g₃, phf 1 R h 1 g₁ g₂ g₃ ^ 2 ≤ gram3 1 1 g₁ g₂ g₃) :
    0 ≤ PsiF 1 1 R h 1 := by
  have h1 := csB (R 0) (R 1 - crossProduct (R 2) (R 0)) (R 2) h _ rfl (fun om q => by
    have e := E_eq R h (om - crossProduct q (R 2)) q
    rw [sub_add_cancel] at e
    set p := om - crossProduct q (R 2)
    have h2 := H (![1, 0, 0], p) (![0, 1, 0], q) (Fv R h p q)
    have z1 : qf 1 1 (![1, 0, 0], p) (Fv R h p q) = 0 := by
      rw [qf_comm (sym_of pd1) (sym_of pd1), ← phf_F, phf_self']
    have z2 : qf 1 1 (![0, 1, 0], q) (Fv R h p q) = 0 := by
      rw [qf_comm (sym_of pd1) (sym_of pd1), ← phf_F, phf_self'']
    rw [phf_F, gram3_eq, z1, z2] at h2
    have h3 := qf_nonneg pd1 pd1 (Fv R h p q)
    have h4 := wdg_nonneg pd1 pd1 (![1, 0, 0], p) (![0, 1, 0], q)
    have h5 : qf 1 1 (Fv R h p q) (Fv R h p q) ≤ wdg 1 1 (![1, 0, 0], p) (![0, 1, 0], q) := by
      rcases h3.lt_or_eq with h6 | h6
      · refine le_of_mul_le_mul_right (a := qf 1 1 (Fv R h p q) (Fv R h p q)) ?_ h6
        simp only [wdg]; linarith
      · rw [← h6]; exact h4
    linarith)
  have := theta_eq (R 0) (R 1) (R 2) R rfl rfl rfl
  rw [psi_one]
  linarith

/-! ## From triples with first parts `e1, e2, e3` to all triples -/

section Comb
variable {U S r : M3} {h ka : ℝ}

def cmb (a : M3) (x y z : W6) (i : Fin 3) : W6 := a i 0 • x + a i 1 • y + a i 2 • z

theorem phf_comb (a : M3) (x y z : W6) :
    phf S r h ka (cmb a x y z 0) (cmb a x y z 1) (cmb a x y z 2) = a.det * phf S r h ka x y z := by
  have h1 : phf S r h ka y x z = - phf S r h ka x y z := phf_swap _ _ _
  have h2 : phf S r h ka y z x = phf S r h ka x y z := (phf_cyc _ _ _).symm
  have h3 : phf S r h ka z x y = phf S r h ka x y z := phf_cyc _ _ _
  have h4 : phf S r h ka z y x = - phf S r h ka x y z := by rw [phf_swap, h2]
  have h5 : phf S r h ka x z y = - phf S r h ka x y z := by rw [phf_swap, h3]
  simp only [cmb, phf_add1, phf_add2, phf_add3, phf_smul1, phf_smul2, phf_smul3, phf_self, phf_self', phf_self'',
    h1, h2, h3, h4, h5]
  rw [Matrix.det_fin_three]; ring

theorem gram3_comb (hU : U.PosDef) (hS : S.PosDef) (a : M3) (x y z : W6) :
    gram3 U S (cmb a x y z 0) (cmb a x y z 1) (cmb a x y z 2) = a.det ^ 2 * gram3 U S x y z := by
  have c1 := qf_comm (sym_of hU) (sym_of hS) y x
  have c2 := qf_comm (sym_of hU) (sym_of hS) z x
  have c3 := qf_comm (sym_of hU) (sym_of hS) z y
  have e : gram3 U S (cmb a x y z 0) (cmb a x y z 1) (cmb a x y z 2) = (a * !![qf U S x x, qf U S x y, qf U S x z;
      qf U S x y, qf U S y y, qf U S y z; qf U S x z, qf U S y z, qf U S z z] * a.transpose).det := by
    unfold gram3
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cmb, qf_add_l, qf_add_r, qf_smul_l, qf_smul_r, c1, c2, c3, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  rw [e, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, gram3]; ring

end Comb

def Emat (g₁ g₂ g₃ : W6) : M3 := Matrix.of ![g₁.1, g₂.1, g₃.1]

theorem tvN_indep (R : M3) (h : ℝ) (hs : R 2 ⬝ᵥ R 2 < 1) (hp : 0 ≤ PsiF 1 1 R h 1) (g₁ g₂ g₃ : W6)
    (hE : (Emat g₁ g₂ g₃).det ≠ 0) : phf 1 R h 1 g₁ g₂ g₃ ^ 2 ≤ gram3 1 1 g₁ g₂ g₃ := by
  have hu : IsUnit (Emat g₁ g₂ g₃).det := hE.isUnit
  have hi := Matrix.nonsing_inv_mul _ hu
  have hdi : (Emat g₁ g₂ g₃)⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hE
  generalize (Emat g₁ g₂ g₃)⁻¹ = a at hi hdi
  have hc : ∀ i, (cmb a g₁ g₂ g₃ i).1 = (1 : M3) i := by
    intro i; rw [← hi]; funext k
    simp [cmb, Matrix.mul_apply, Fin.sum_univ_three, Emat]
  have h0 : cmb a g₁ g₂ g₃ 0 = (![1, 0, 0], (cmb a g₁ g₂ g₃ 0).2) := by
    exact Prod.ext ((hc 0).trans one_row0) rfl
  have h1 : cmb a g₁ g₂ g₃ 1 = (![0, 1, 0], (cmb a g₁ g₂ g₃ 1).2) := by
    exact Prod.ext ((hc 1).trans one_row1) rfl
  have h2 := tvN_base R h hs hp (cmb a g₁ g₂ g₃ 0).2 (cmb a g₁ g₂ g₃ 1).2 (cmb a g₁ g₂ g₃ 2)
  rw [← h0, ← h1, phf_comb, gram3_comb pd1 pd1, mul_pow] at h2
  exact le_of_mul_le_mul_left h2 (by positivity)

theorem tvN (R : M3) (h : ℝ) (hs : R 2 ⬝ᵥ R 2 < 1) (hp : 0 ≤ PsiF 1 1 R h 1) (g₁ g₂ g₃ : W6) :
    phf 1 R h 1 g₁ g₂ g₃ ^ 2 ≤ gram3 1 1 g₁ g₂ g₃ := by
  let d (i : Fin 3) : W6 := ((1 : M3) i, 0)
  let S : Set ℝ := {t | phf 1 R h 1 (g₁ + t • d 0) (g₂ + t • d 1) (g₃ + t • d 2) ^ 2 ≤
    gram3 1 1 (g₁ + t • d 0) (g₂ + t • d 1) (g₃ + t • d 2)}
  have hcl : IsClosed S := by
    refine isClosed_le ?_ ?_
    · simp only [phf_add1, phf_add2, phf_add3, phf_smul1, phf_smul2, phf_smul3]; fun_prop
    · simp only [gram3_eq, qf_add_l, qf_add_r, qf_smul_l, qf_smul_r]; fun_prop
  let P := (-(Emat g₁ g₂ g₃)).charpoly
  have hfin : {t : ℝ | P.IsRoot t}.Finite := Polynomial.finite_setOfPred_isRoot (Matrix.charpoly_monic _).ne_zero
  have hsub : {t : ℝ | P.IsRoot t}ᶜ ⊆ S := by
    intro t ht
    refine tvN_indep R h hs hp _ _ _ ?_
    have e : Emat (g₁ + t • d 0) (g₂ + t • d 1) (g₃ + t • d 2) = Matrix.scalar _ t - (-(Emat g₁ g₂ g₃)) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Emat, d, add_comm]
    rw [e, ← Matrix.eval_charpoly]
    exact ht
  have hd : Dense ({t : ℝ | P.IsRoot t}ᶜ) := hfin.countable.dense_compl ℝ
  have h0 : (0 : ℝ) ∈ S := by
    have := hcl.closure_subset_iff.2 hsub (hd 0)
    exact this
  simpa [S] using h0

/-! ## Normalisation -/

theorem quad_LL (L : M3) (x y : V3) : x ⬝ᵥ ((L * L.transpose) *ᵥ y) =
    (L.transpose *ᵥ x) ⬝ᵥ ((1 : M3) *ᵥ (L.transpose *ᵥ y)) := by
  rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

theorem det3_mul (L : M3) (x y z : V3) : crossProduct (L *ᵥ x) (L *ᵥ y) ⬝ᵥ (L *ᵥ z) =
    L.det * (crossProduct x y ⬝ᵥ z) := by
  rw [Matrix.det_fin_three]
  simp only [dot3, cross_apply, mulVec, Matrix.cons_val]; ring

def nn (L Q : M3) (g : W6) : W6 := (L.transpose *ᵥ g.1, Q.transpose *ᵥ g.2)

theorem qf_nn (L Q : M3) (g g' : W6) : qf (L * L.transpose) (Q * Q.transpose) g g' = qf 1 1 (nn L Q g) (nn L Q g') := by
  simp only [qf, nn, quad_LL]

theorem phf_nn (L Q r : M3) (h : ℝ) (hL : L.det ≠ 0) (g₁ g₂ g₃ : W6) :
    phf (Q * Q.transpose) r h Q.det g₁ g₂ g₃ =
      phf 1 (L.det⁻¹ • (L.transpose * r * Q)) (h / L.det) 1 (nn L Q g₁) (nn L Q g₂) (nn L Q g₃) := by
  have key : ∀ x y z : V3, crossProduct (L.transpose *ᵥ x) (L.transpose *ᵥ y) ⬝ᵥ
      ((L.det⁻¹ • (L.transpose * r * Q)) *ᵥ ((1 : M3) *ᵥ (Q.transpose *ᵥ z))) =
      crossProduct x y ⬝ᵥ (r *ᵥ ((Q * Q.transpose) *ᵥ z)) := by
    intro x y z
    have e : (L.det⁻¹ • (L.transpose * r * Q)) *ᵥ ((1 : M3) *ᵥ (Q.transpose *ᵥ z)) =
        L.det⁻¹ • (L.transpose *ᵥ (r *ᵥ ((Q * Q.transpose) *ᵥ z))) := by
      rw [Matrix.one_mulVec, Matrix.smul_mulVec]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [e, dotProduct_smul, det3_mul, Matrix.det_transpose, smul_eq_mul, inv_mul_cancel_left₀ hL]
  simp only [phf, nn, det3, key]
  rw [det3_mul, det3_mul, Matrix.det_transpose, Matrix.det_transpose]
  field_simp

theorem PsiF_nn (L Q r : M3) (h : ℝ) (hL : L.det ≠ 0) :
    PsiF (L * L.transpose) (Q * Q.transpose) r h Q.det =
      L.det ^ 2 * PsiF 1 1 (L.det⁻¹ • (L.transpose * r * Q)) (h / L.det) 1 := by
  have e1 : ip (L * L.transpose) (r * (Q * Q.transpose) * r.transpose) =
      ((L.transpose * r * Q) * (L.transpose * r * Q).transpose).trace := by
    rw [ip]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have e2 : ip 1 ((L.det⁻¹ • (L.transpose * r * Q)) * 1 * (L.det⁻¹ • (L.transpose * r * Q)).transpose) =
      L.det⁻¹ ^ 2 * ((L.transpose * r * Q) * (L.transpose * r * Q).transpose).trace := by
    simp only [ip, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.transpose_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring
  have e3 : (L.det⁻¹ • (L.transpose * r * Q)).det = L.det⁻¹ ^ 3 * (L.det * r.det * Q.det) := by
    rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; simp
  rw [PsiF, PsiF, e1, e2, e3, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one]
  field_simp

theorem row_nn (L Q r : M3) (hL : L.det = L 0 0 * L 1 1 * L 2 2) (h0 : 0 < L 0 0) (h1 : 0 < L 1 1) (h2 : 0 < L 2 2)
    (z1 : L 0 1 = 0) (z2 : L 0 2 = 0) (z3 : L 1 2 = 0) :
    (L.det⁻¹ • (L.transpose * r * Q)) 2 ⬝ᵥ (L.det⁻¹ • (L.transpose * r * Q)) 2 =
      (cof (L * L.transpose) 2 2)⁻¹ * (r * (Q * Q.transpose) * r.transpose) 2 2 := by
  have e1 : cof (L * L.transpose) 2 2 = (L 0 0 * L 1 1) ^ 2 := by
    simp [cof, Matrix.adjugate_fin_three, Matrix.mul_apply, Fin.sum_univ_three, z1, z2, z3]; ring
  have e2 : (L.det⁻¹ • (L.transpose * r * Q)) 2 = (L 0 0 * L 1 1)⁻¹ • (r * Q) 2 := by
    funext k
    have : (L.transpose * r * Q) 2 k = L 2 2 * (r * Q) 2 k := by
      rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_three]
      simp only [Matrix.transpose_apply, z2, z3]; ring
    show L.det⁻¹ * (L.transpose * r * Q) 2 k = (L 0 0 * L 1 1)⁻¹ * (r * Q) 2 k
    rw [this, hL]; field_simp
  have e3 : r * (Q * Q.transpose) * r.transpose = (r * Q) * (r * Q).transpose := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [e1, e2, e3, Matrix.mul_apply, dotProduct_smul, smul_dotProduct, dot3, Fin.sum_univ_three]
  simp only [Matrix.transpose_apply, smul_eq_mul]
  ring

theorem factor {U S : M3} {ka : ℝ} (hU : U.PosDef) (hS : S.PosDef) (hk : 0 < ka) (hd : S.det = ka ^ 2) :
    ∃ L Q : M3, 0 < L 0 0 ∧ 0 < L 1 1 ∧ 0 < L 2 2 ∧ L 0 1 = 0 ∧ L 0 2 = 0 ∧ L 1 2 = 0 ∧ L.det = L 0 0 * L 1 1 * L 2 2 ∧
      U = L * L.transpose ∧ S = Q * Q.transpose ∧ Q.det = ka := by
  obtain ⟨L, l0, l1, l2, z1, z2, z3, hL⟩ := cholL hU
  obtain ⟨Q, q0, q1, q2, w1, w2, w3, hQ⟩ := cholL hS
  have dQ : Q.det = Q 0 0 * Q 1 1 * Q 2 2 := by rw [Matrix.det_fin_three, w1, w2, w3]; ring
  have dQp : 0 < Q.det := by rw [dQ]; positivity
  refine ⟨L, Q, l0, l1, l2, z1, z2, z3, by rw [Matrix.det_fin_three, z1, z2, z3]; ring, hL, hQ, ?_⟩
  rw [hQ, Matrix.det_mul, Matrix.det_transpose] at hd
  nlinarith

theorem gram3_nn (L Q : M3) (g₁ g₂ g₃ : W6) : gram3 (L * L.transpose) (Q * Q.transpose) g₁ g₂ g₃ =
    gram3 1 1 (nn L Q g₁) (nn L Q g₂) (nn L Q g₃) := by simp only [gram3_eq, qf_nn]

theorem tv_main : tv_st := by
  intro U S r h ka hU hS hk hd hc hp g₁ g₂ g₃
  refine le_trans ?_ (gram3_le hU hS g₁ g₂ g₃)
  obtain ⟨L, Q, l0, l1, l2, z1, z2, z3, dL, rfl, rfl, rfl⟩ := factor hU hS hk hd
  have dLp : 0 < L.det := by rw [dL]; positivity
  rw [phf_nn L Q r h dLp.ne', gram3_nn]
  rw [PsiF_nn L Q r h dLp.ne'] at hp
  refine tvN _ _ ?_ (nonneg_of_mul_nonneg_right hp (by positivity)) _ _ _
  rw [row_nn L Q r dL l0 l1 l2 z1 z2 z3]
  have hN : 0 ≤ (r * (Q * Q.transpose) * r.transpose) 2 2 := by
    have := (hS.posSemidef.mul_mul_conjTranspose_same r).diag_nonneg (i := 2)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  rw [inv_mul_lt_iff₀ (lt_of_le_of_lt hN hc), mul_one]
  exact hc

theorem tv_conv_main : tv_conv_st := by
  intro U S r h ka hU hS hk hd H
  obtain ⟨L, Q, l0, l1, l2, z1, z2, z3, dL, rfl, rfl, rfl⟩ := factor hU hS hk hd
  have dLp : 0 < L.det := by rw [dL]; positivity
  rw [PsiF_nn L Q r h dLp.ne']
  refine mul_nonneg (by positivity) (conv_N _ _ fun g₁ g₂ g₃ => ?_)
  have uL : IsUnit L.transpose.det := by rw [Matrix.det_transpose]; exact dLp.ne'.isUnit
  have uQ : IsUnit Q.transpose.det := by rw [Matrix.det_transpose]; exact hk.ne'.isUnit
  have e : ∀ g : W6, nn L Q (L.transpose⁻¹ *ᵥ g.1, Q.transpose⁻¹ *ᵥ g.2) = g := by
    intro g
    simp only [nn, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ uL, Matrix.mul_nonsing_inv _ uQ, Matrix.one_mulVec]
  have := H (L.transpose⁻¹ *ᵥ g₁.1, Q.transpose⁻¹ *ᵥ g₁.2) (L.transpose⁻¹ *ᵥ g₂.1, Q.transpose⁻¹ *ᵥ g₂.2)
    (L.transpose⁻¹ *ᵥ g₃.1, Q.transpose⁻¹ *ᵥ g₃.2)
  rw [phf_nn L Q r h dLp.ne', gram3_nn] at this
  simpa only [e] using this

end TwoVectorAux
end Three
