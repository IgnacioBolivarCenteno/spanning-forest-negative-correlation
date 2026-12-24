import Mathlib

/-!
# Sylvester's criterion for `3 × 3` Hermitian matrices over `ℂ`

For `A : Matrix (Fin 3) (Fin 3) ℂ` with `A.IsHermitian`:

* `posSemidef_minors_nonneg`: if `A.PosSemidef`, then all seven principal minors (the three
  diagonal entries, the three `2 × 2` principal minors, and `det A`) have nonnegative real part.
* `posDef_iff_leading_minors_pos`: `A.PosDef` iff the three leading principal
  minors (`A 0 0`, `A 0 0 * A 1 1 - A 0 1 * A 1 0`, `A.det`) have strictly positive real part.
* `posSemidef_of_minors_nonneg`: if all seven principal minors have nonnegative
  real part, then `A.PosSemidef`.
* `posSemidef_iff_minors_nonneg`: the full equivalence for `A.PosSemidef`.
-/

namespace KGW

open Matrix Complex
open scoped ComplexOrder

section Helpers

private lemma isHermitian_star_entry {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.IsHermitian)
    (i j : Fin 3) : star (A i j) = A j i := by
  have h := congr_fun (congr_fun hA j) i
  simpa [Matrix.conjTranspose_apply] using h

private lemma isHermitian_diag_im {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.IsHermitian)
    (i : Fin 3) : (A i i).im = 0 := by
  exact Complex.conj_eq_iff_im.mp (isHermitian_star_entry hA i i)

private lemma isHermitian_minor2_im {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.IsHermitian)
    (i j : Fin 3) : (A i i * A j j - A i j * A j i).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  change star (A i i * A j j - A i j * A j i) = A i i * A j j - A i j * A j i
  simp only [star_sub, star_mul, isHermitian_star_entry hA]
  ring

private lemma isHermitian_det_im {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.IsHermitian) :
    (A.det).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  change star A.det = A.det
  rw [← Matrix.det_conjTranspose, hA.eq]

private lemma isHermitian_quad_im {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.IsHermitian)
    (x : Fin 3 → ℂ) : (star x ⬝ᵥ (A *ᵥ x)).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  change star (star x ⬝ᵥ (A *ᵥ x)) = star x ⬝ᵥ (A *ᵥ x)
  symm
  calc star x ⬝ᵥ (A *ᵥ x)
      = star (star (A *ᵥ x) ⬝ᵥ x) := star_dotProduct x (A *ᵥ x)
    _ = star ((star x ᵥ* Aᴴ) ⬝ᵥ x) := by rw [Matrix.star_mulVec]
    _ = star ((star x ᵥ* A) ⬝ᵥ x) := by rw [hA.eq]
    _ = star (star x ⬝ᵥ (A *ᵥ x)) := by rw [← Matrix.dotProduct_mulVec]

private lemma mul_re_of_im_zero {z w : ℂ} (hz : z.im = 0) (hw : w.im = 0) :
    (z * w).re = z.re * w.re := by
  simp [Complex.mul_re, hz, hw]

private lemma star_mul_self_re (z : ℂ) : (star z * z).re = Complex.normSq z := by
  simp [Complex.mul_re, Complex.normSq_apply]

private lemma star_mul_self_im (z : ℂ) : (star z * z).im = 0 := by
  simp [Complex.mul_im]
  ring

private lemma minor2_nonneg_of_posSemidef {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.PosSemidef)
    (i j : Fin 3) : 0 ≤ (A i i * A j j - A i j * A j i).re := by
  have hsub : (A.submatrix ![i, j] ![i, j]).PosSemidef := hA.submatrix ![i, j]
  have hdet : 0 ≤ (A.submatrix ![i, j] ![i, j]).det := hsub.det_nonneg
  rw [Matrix.det_fin_two] at hdet
  simpa using (RCLike.nonneg_iff.mp hdet).1

/-- Two-step completing-the-square identity for a `3 × 3` Hermitian matrix. -/
private lemma quad_identity {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.IsHermitian) (x : Fin 3 → ℂ) :
    A 0 0 * (A 0 0 * A 1 1 - A 0 1 * A 1 0) * (star x ⬝ᵥ (A *ᵥ x)) =
      (A 0 0 * A 1 1 - A 0 1 * A 1 0) *
        (star (A 0 0 * x 0 + A 0 1 * x 1 + A 0 2 * x 2) *
          (A 0 0 * x 0 + A 0 1 * x 1 + A 0 2 * x 2)) +
      star ((A 0 0 * A 1 1 - A 0 1 * A 1 0) * x 1 + (A 0 0 * A 1 2 - A 1 0 * A 0 2) * x 2) *
        ((A 0 0 * A 1 1 - A 0 1 * A 1 0) * x 1 + (A 0 0 * A 1 2 - A 1 0 * A 0 2) * x 2) +
      A 0 0 * A.det * (star (x 2) * x 2) := by
  have hstar_m01 : star (A 0 0 * A 1 1 - A 0 1 * A 1 0) = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
    simp only [star_sub, star_mul, isHermitian_star_entry hA]
    ring
  have hstar_u : star (A 0 0 * x 0 + A 0 1 * x 1 + A 0 2 * x 2) =
      A 0 0 * star (x 0) + A 1 0 * star (x 1) + A 2 0 * star (x 2) := by
    simp only [star_add, star_mul, isHermitian_star_entry hA]
    ring
  have hstar_w : star (A 0 0 * A 1 2 - A 1 0 * A 0 2) = A 0 0 * A 2 1 - A 0 1 * A 2 0 := by
    simp only [star_sub, star_mul, isHermitian_star_entry hA]
    ring
  have hstar_v : star ((A 0 0 * A 1 1 - A 0 1 * A 1 0) * x 1 +
        (A 0 0 * A 1 2 - A 1 0 * A 0 2) * x 2) =
      (A 0 0 * A 1 1 - A 0 1 * A 1 0) * star (x 1) +
        (A 0 0 * A 2 1 - A 0 1 * A 2 0) * star (x 2) := by
    simp only [star_add, star_mul, hstar_m01, hstar_w]
    ring
  rw [hstar_u, hstar_v, Matrix.det_fin_three]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Pi.star_apply]
  ring

/-- Real-part form of `quad_identity`. -/
private lemma quad_re_identity {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.IsHermitian) (x : Fin 3 → ℂ) :
    (A 0 0).re * (A 0 0 * A 1 1 - A 0 1 * A 1 0).re * (star x ⬝ᵥ (A *ᵥ x)).re =
      (A 0 0 * A 1 1 - A 0 1 * A 1 0).re *
        Complex.normSq (A 0 0 * x 0 + A 0 1 * x 1 + A 0 2 * x 2) +
      Complex.normSq ((A 0 0 * A 1 1 - A 0 1 * A 1 0) * x 1 +
        (A 0 0 * A 1 2 - A 1 0 * A 0 2) * x 2) +
      (A 0 0).re * (A.det).re * Complex.normSq (x 2) := by
  have h := congrArg Complex.re (quad_identity hA x)
  set m01 : ℂ := A 0 0 * A 1 1 - A 0 1 * A 1 0
  set u : ℂ := A 0 0 * x 0 + A 0 1 * x 1 + A 0 2 * x 2
  set v : ℂ := m01 * x 1 + (A 0 0 * A 1 2 - A 1 0 * A 0 2) * x 2
  have h00_im : (A 0 0).im = 0 := isHermitian_diag_im hA 0
  have hm01_im : m01.im = 0 := isHermitian_minor2_im hA 0 1
  have hdet_im : (A.det).im = 0 := isHermitian_det_im hA
  have hq_im : (star x ⬝ᵥ (A *ᵥ x)).im = 0 := isHermitian_quad_im hA x
  have h00m_im : (A 0 0 * m01).im = 0 := by simp [Complex.mul_im, h00_im, hm01_im]
  have h00d_im : (A 0 0 * A.det).im = 0 := by simp [Complex.mul_im, h00_im, hdet_im]
  rw [mul_re_of_im_zero h00m_im hq_im, mul_re_of_im_zero h00_im hm01_im] at h
  rw [Complex.add_re, Complex.add_re,
    mul_re_of_im_zero hm01_im (star_mul_self_im u), star_mul_self_re u,
    star_mul_self_re v,
    mul_re_of_im_zero h00d_im (star_mul_self_im (x 2)), mul_re_of_im_zero h00_im hdet_im,
    star_mul_self_re (x 2)] at h
  exact h

end Helpers

/-- **Necessity of Sylvester's criterion (PSD).** If a `3 × 3` complex matrix `A` is positive
semidefinite, then all seven principal minors (diagonal entries, `2 × 2` principal minors,
and `det A`) have nonnegative real part. -/
theorem posSemidef_minors_nonneg {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.PosSemidef) :
    (0 ≤ (A 0 0).re ∧ 0 ≤ (A 1 1).re ∧ 0 ≤ (A 2 2).re) ∧
    (0 ≤ (A 0 0 * A 1 1 - A 0 1 * A 1 0).re ∧
     0 ≤ (A 0 0 * A 2 2 - A 0 2 * A 2 0).re ∧
     0 ≤ (A 1 1 * A 2 2 - A 1 2 * A 2 1).re) ∧
    0 ≤ (A.det).re := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact (RCLike.nonneg_iff.mp (hA.diag_nonneg (i := 0))).1
  · exact (RCLike.nonneg_iff.mp (hA.diag_nonneg (i := 1))).1
  · exact (RCLike.nonneg_iff.mp (hA.diag_nonneg (i := 2))).1
  · exact minor2_nonneg_of_posSemidef hA 0 1
  · exact minor2_nonneg_of_posSemidef hA 0 2
  · exact minor2_nonneg_of_posSemidef hA 1 2
  · exact (RCLike.nonneg_iff.mp hA.det_nonneg).1

/-- **Sylvester's criterion (positive definite, `3 × 3`).** A `3 × 3` Hermitian matrix over `ℂ`
is positive definite iff its three leading principal minors have strictly positive real part. -/
theorem posDef_iff_leading_minors_pos {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.IsHermitian) :
    A.PosDef ↔
      0 < (A 0 0).re ∧
      0 < (A 0 0 * A 1 1 - A 0 1 * A 1 0).re ∧
      0 < (A.det).re := by
  constructor
  · intro hpd
    refine ⟨?_, ?_, ?_⟩
    · exact (RCLike.pos_iff.mp (hpd.diag_pos (i := 0))).1
    · have hinj : Function.Injective (![0, 1] : Fin 2 → Fin 3) := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all
      have hdet : 0 < (A.submatrix ![0, 1] ![0, 1]).det := (hpd.submatrix hinj).det_pos
      rw [Matrix.det_fin_two] at hdet
      simpa using (RCLike.pos_iff.mp hdet).1
    · exact (RCLike.pos_iff.mp hpd.det_pos).1
  · rintro ⟨hd1, hd2, hd3⟩
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hA, fun x hx => ?_⟩
    rw [RCLike.pos_iff]
    refine ⟨?_, isHermitian_quad_im hA x⟩
    change 0 < (star x ⬝ᵥ (A *ᵥ x)).re
    have hid := quad_re_identity hA x
    set m01 : ℂ := A 0 0 * A 1 1 - A 0 1 * A 1 0
    set u : ℂ := A 0 0 * x 0 + A 0 1 * x 1 + A 0 2 * x 2
    set w : ℂ := A 0 0 * A 1 2 - A 1 0 * A 0 2
    set v : ℂ := m01 * x 1 + w * x 2
    have hnu : 0 ≤ Complex.normSq u := Complex.normSq_nonneg u
    have hnv : 0 ≤ Complex.normSq v := Complex.normSq_nonneg v
    have hnx2 : 0 ≤ Complex.normSq (x 2) := Complex.normSq_nonneg (x 2)
    rcases lt_or_ge 0 (star x ⬝ᵥ (A *ᵥ x)).re with hpos | hle
    · exact hpos
    exfalso
    have hlhs : (A 0 0).re * m01.re * (star x ⬝ᵥ (A *ᵥ x)).re ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_pos hd1 hd2).le hle
    have hx2_zero : x 2 = 0 := by
      have h0 : Complex.normSq (x 2) = 0 := by
        nlinarith [mul_nonneg hd2.le hnu, mul_pos hd1 hd3]
      exact Complex.normSq_eq_zero.mp h0
    have hv_zero : v = 0 := by
      have h0 : Complex.normSq v = 0 := by
        nlinarith [mul_nonneg hd2.le hnu, mul_nonneg (mul_pos hd1 hd3).le hnx2]
      exact Complex.normSq_eq_zero.mp h0
    have hm01_ne : m01 ≠ 0 := by
      intro h0
      rw [h0, Complex.zero_re] at hd2
      exact lt_irrefl 0 hd2
    have hx1_zero : x 1 = 0 := by
      have : m01 * x 1 = 0 := by simpa [v, hx2_zero] using hv_zero
      exact (mul_eq_zero.mp this).resolve_left hm01_ne
    have hu_zero : u = 0 := by
      have h0 : Complex.normSq u = 0 := by
        nlinarith [mul_nonneg (mul_pos hd1 hd3).le hnx2]
      exact Complex.normSq_eq_zero.mp h0
    have h00_ne : A 0 0 ≠ 0 := by
      intro h0
      rw [h0, Complex.zero_re] at hd1
      exact lt_irrefl 0 hd1
    have hx0_zero : x 0 = 0 := by
      have : A 0 0 * x 0 = 0 := by simpa [u, hx1_zero, hx2_zero] using hu_zero
      exact (mul_eq_zero.mp this).resolve_left h00_ne
    apply hx
    funext i
    fin_cases i
    · exact hx0_zero
    · exact hx1_zero
    · exact hx2_zero

/-- **Sufficiency of Sylvester's criterion (PSD, `3 × 3`).** If a `3 × 3` Hermitian matrix `A`
over `ℂ` has all seven principal minors with nonnegative real part, then `A` is positive
semidefinite. -/
theorem posSemidef_of_minors_nonneg {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.IsHermitian)
    (hd0 : 0 ≤ (A 0 0).re) (hd1 : 0 ≤ (A 1 1).re) (hd2 : 0 ≤ (A 2 2).re)
    (hm01 : 0 ≤ (A 0 0 * A 1 1 - A 0 1 * A 1 0).re)
    (hm02 : 0 ≤ (A 0 0 * A 2 2 - A 0 2 * A 2 0).re)
    (hm12 : 0 ≤ (A 1 1 * A 2 2 - A 1 2 * A 2 1).re)
    (hdet : 0 ≤ (A.det).re) : A.PosSemidef := by
  have hpert : ∀ ε : ℝ, 0 < ε → (A + (ε : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)).PosDef := by
    intro ε hε
    set B : Matrix (Fin 3) (Fin 3) ℂ := A + (ε : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
    have hB_herm : B.IsHermitian := by
      ext i j
      simp only [B, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, star_add, star_smul, Complex.star_def, Complex.conj_ofReal,
        isHermitian_star_entry hA]
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji]
    rw [posDef_iff_leading_minors_pos hB_herm]
    refine ⟨?_, ?_, ?_⟩
    · have h0 : (B 0 0).re = (A 0 0).re + ε := by simp [B]
      linarith
    · have h1 : B 0 0 * B 1 1 - B 0 1 * B 1 0 =
          (A 0 0 * A 1 1 - A 0 1 * A 1 0) + (ε : ℂ) * (A 0 0 + A 1 1) + (ε : ℂ) ^ 2 := by
        simp [B]
        ring
      have h1re : (B 0 0 * B 1 1 - B 0 1 * B 1 0).re =
          (A 0 0 * A 1 1 - A 0 1 * A 1 0).re + ε * ((A 0 0).re + (A 1 1).re) + ε ^ 2 := by
        rw [h1]
        simp [Complex.mul_re, pow_two]
      nlinarith
    · have h2 : B.det = A.det +
          (ε : ℂ) * ((A 0 0 * A 1 1 - A 0 1 * A 1 0) +
                     (A 0 0 * A 2 2 - A 0 2 * A 2 0) +
                     (A 1 1 * A 2 2 - A 1 2 * A 2 1)) +
          (ε : ℂ) ^ 2 * (A 0 0 + A 1 1 + A 2 2) + (ε : ℂ) ^ 3 := by
        simp only [B, Matrix.det_fin_three, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
        simp only [Fin.isValue, ↓reduceIte, smul_eq_mul, mul_one,
          Fin.reduceEq, mul_zero, add_zero]
        ring
      have h2re : (B.det).re = (A.det).re +
          ε * ((A 0 0 * A 1 1 - A 0 1 * A 1 0).re +
               (A 0 0 * A 2 2 - A 0 2 * A 2 0).re +
               (A 1 1 * A 2 2 - A 1 2 * A 2 1).re) +
          ε ^ 2 * ((A 0 0).re + (A 1 1).re + (A 2 2).re) + ε ^ 3 := by
        rw [h2]
        simp [Complex.mul_re, pow_two, pow_three]
      nlinarith [sq_nonneg ε, pow_pos hε 3]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hA, fun x => ?_⟩
  rw [RCLike.nonneg_iff]
  refine ⟨?_, isHermitian_quad_im hA x⟩
  change 0 ≤ (star x ⬝ᵥ (A *ᵥ x)).re
  set S : ℝ := (star x ⬝ᵥ x).re
  have hS : 0 ≤ S := by
    have hSeq : S = Complex.normSq (x 0) + Complex.normSq (x 1) + Complex.normSq (x 2) := by
      simp only [S, dotProduct, Fin.sum_univ_three, Pi.star_apply, Complex.add_re,
        star_mul_self_re]
    rw [hSeq]
    exact add_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
      (Complex.normSq_nonneg _)
  apply le_of_forall_pos_le_add
  intro δ hδ
  have hS1 : 0 < S + 1 := by linarith
  set ε : ℝ := δ / (S + 1)
  have hε : 0 < ε := div_pos hδ hS1
  have hB := (hpert ε hε).posSemidef.dotProduct_mulVec_nonneg x
  have hBre : 0 ≤ (star x ⬝ᵥ ((A + (ε : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ x)).re :=
    (RCLike.nonneg_iff.mp hB).1
  have hexp : (star x ⬝ᵥ ((A + (ε : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ x)).re =
      (star x ⬝ᵥ (A *ᵥ x)).re + ε * S := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, Complex.add_re, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hεS : ε * S ≤ δ := by
    have : S / (S + 1) ≤ 1 := (div_le_one hS1).mpr (by linarith)
    calc ε * S = δ * (S / (S + 1)) := by simp [ε]; ring
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left this hδ.le
      _ = δ := mul_one δ
  linarith

/-- **Sylvester's criterion (positive semidefinite, `3 × 3`).** A `3 × 3` Hermitian matrix `A`
over `ℂ` is positive semidefinite iff all three diagonal entries, all three `2 × 2` principal
minors, and `det A` have nonnegative real part. -/
theorem posSemidef_iff_minors_nonneg {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.IsHermitian) :
    A.PosSemidef ↔
      (0 ≤ (A 0 0).re ∧ 0 ≤ (A 1 1).re ∧ 0 ≤ (A 2 2).re) ∧
      (0 ≤ (A 0 0 * A 1 1 - A 0 1 * A 1 0).re ∧
       0 ≤ (A 0 0 * A 2 2 - A 0 2 * A 2 0).re ∧
       0 ≤ (A 1 1 * A 2 2 - A 1 2 * A 2 1).re) ∧
      0 ≤ (A.det).re :=
  ⟨posSemidef_minors_nonneg, fun ⟨⟨hd0, hd1, hd2⟩, ⟨hm01, hm02, hm12⟩, hdet⟩ =>
    posSemidef_of_minors_nonneg hA hd0 hd1 hd2 hm01 hm02 hm12 hdet⟩

end KGW
