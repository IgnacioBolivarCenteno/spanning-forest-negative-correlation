import Stars.Certificates.Nonnegative
import ThreeVertices.TableProduct

/-!
# Gluing: the product of two tables with certificates has a certificate

The atoms of the product are the pairs of atoms; the matrices `R` and `L` are added.
-/

open KGW Finset Matrix
namespace Stars
open Three

/-! ## Matrices -/

/-- `tr (A P B P)` with `P` antidiagonal, entries 1, -1, -1, 1, written with the entries on and above the diagonal. -/
def mix (A B : Fin 4 → Fin 4 → ℝ) : ℝ :=
  A 0 0 * B 3 3 + A 3 3 * B 0 0 + A 1 1 * B 2 2 + A 2 2 * B 1 1 + 2 * (A 0 3 * B 0 3 + A 1 2 * B 1 2)
    - 2 * (A 0 1 * B 2 3 + A 2 3 * B 0 1 + A 0 2 * B 1 3 + A 1 3 * B 0 2)

/-- The quadratic form of the entries on and above the diagonal. -/
def qf (A : Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  A 0 0 * x 0 ^ 2 + A 1 1 * x 1 ^ 2 + A 2 2 * x 2 ^ 2 + A 3 3 * x 3 ^ 2 + 2 * A 0 1 * x 0 * x 1 + 2 * A 0 2 * x 0 * x 2
    + 2 * A 0 3 * x 0 * x 3 + 2 * A 1 2 * x 1 * x 2 + 2 * A 1 3 * x 1 * x 3 + 2 * A 2 3 * x 2 * x 3

theorem qf_nonneg {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : A.PosSemidef) (x : Fin 4 → ℝ) : 0 ≤ qf A x := by
  have sA : ∀ i j, A j i = A i j := fun i j => by simpa using hA.1.apply i j
  have h := form_nonneg hA x
  simp only [Fin.sum_univ_four, sA 0 1, sA 0 2, sA 0 3, sA 1 2, sA 1 3, sA 2 3] at h
  exact h.trans_eq (by unfold qf; ring)

theorem mix_nonneg {A : Fin 4 → Fin 4 → ℝ} {B : Matrix (Fin 4) (Fin 4) ℝ} (hA : ∀ x, 0 ≤ qf A x) (hB : B.PosSemidef) :
    0 ≤ mix A B := by
  obtain ⟨m, v, hv⟩ := posSemidef_iff_eq_sum_vecMulVec.1 hB
  have hv' : ∀ i j, B i j = ∑ k, v k i * v k j := fun i j => by
    rw [hv, Matrix.sum_apply]; simp [vecMulVec_apply]
  have h : mix A B = ∑ k, qf A ![v k 3, -v k 2, -v k 1, v k 0] := by
    simp only [mix, hv', mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    simp only [qf, Matrix.cons_val]; ring
  rw [h]; exact sum_nonneg fun k _ => hA _

/-- A symmetric matrix from the entries on and above the diagonal. -/
def symm (A : Fin 4 → Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![A 0 0, A 0 1, A 0 2, A 0 3; A 0 1, A 1 1, A 1 2, A 1 3; A 0 2, A 1 2, A 2 2, A 2 3; A 0 3, A 1 3, A 2 3, A 3 3]

theorem symm_psd {A : Fin 4 → Fin 4 → ℝ} (hA : ∀ x, 0 ≤ qf A x) : (symm A).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [symm]
  · refine (hA x).trans_eq ?_
    simp only [qf, symm, dotProduct, mulVec, Fin.sum_univ_four, star_trivial, Pi.star_apply, Matrix.of_apply, Matrix.cons_val]
    ring

theorem mix_symm (A B : Fin 4 → Fin 4 → ℝ) : mix A (symm B) = mix A B := by
  simp only [mix, symm, Matrix.of_apply, Matrix.cons_val]

theorem mix_nonneg' {A B : Fin 4 → Fin 4 → ℝ} (hA : ∀ x, 0 ≤ qf A x) (hB : ∀ x, 0 ≤ qf B x) : 0 ≤ mix A B := by
  rw [← mix_symm]; exact mix_nonneg hA (symm_psd hB)

/-! ## Means -/

/-- Coefficients of the part of `sd (w + r) (X + L)` that is linear in `w`. -/
noncomputable def ca (r : Fin 4 → ℝ) (L : Fin 4 → Fin 4 → ℝ) : Fin 4 → ℝ :=
  let s := det4 r - (L 0 3 - L 1 2)
  ![2 * (r 3 * s + r 0 * L 3 3 + r 3 * L 0 3 - r 1 * L 2 3 - r 2 * L 1 3),
    2 * (-r 2 * s + r 1 * L 2 2 + r 2 * L 1 2 - r 0 * L 2 3 - r 3 * L 0 2),
    2 * (-r 1 * s + r 2 * L 1 1 + r 1 * L 1 2 - r 3 * L 0 1 - r 0 * L 1 3),
    2 * (r 0 * s + r 3 * L 0 0 + r 0 * L 0 3 - r 2 * L 0 1 - r 1 * L 0 2)]

theorem sd_add (w r : Fin 4 → ℝ) (X L : Fin 4 → Fin 4 → ℝ) : sd (fun a => w a + r a) (fun a b => X a b + L a b) =
    sd w X + sd r L + mix (fun a b => r a * r b + L a b) (fun a b => w a * w b + X a b)
      + det4 r * (2 * (det4 w - (X 0 3 - X 1 2))) + (L 0 3 - L 1 2) * (-2 * (det4 w + X 0 3 - X 1 2))
      + (ca r L 0 * w 0 + ca r L 1 * w 1 + ca r L 2 * w 2 + ca r L 3 * w 3)
      + (r 0 * ca w X 0 + r 1 * ca w X 1 + r 2 * ca w X 2 + r 3 * ca w X 3) := by
  simp only [sd, sdet, mix, ca, det4, Matrix.cons_val]; ring

theorem mix_sum {ι : Type*} [Fintype ι] (q : ι → ℝ) (A : ι → Fin 4 → Fin 4 → ℝ) (B : Fin 4 → Fin 4 → ℝ) :
    ∑ i, q i * mix (A i) B = mix (fun a b => ∑ i, q i * A i a b) B := by
  simp only [mix, sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem mix_comm (A B : Fin 4 → Fin 4 → ℝ) : mix A B = mix B A := by unfold mix; ring

/-- The mean over the atoms of one certificate. -/
theorem mean_sd {ι : Type*} [Fintype ι] (q : ι → ℝ) (r : ι → Fin 4 → ℝ) (L : ι → Fin 4 → Fin 4 → ℝ) (σ : ℝ)
    (h1 : ∑ i, q i = 1) (hr : ∀ a, ∑ i, q i * r i a = 0) (hd : ∑ i, q i * det4 (r i) = 0)
    (hs : ∑ i, q i * (L i 0 3 - L i 1 2) = -σ) (w : Fin 4 → ℝ) (X : Fin 4 → Fin 4 → ℝ) :
    ∑ i, q i * sd (fun a => w a + r i a) (fun a b => X a b + L i a b) = sd w X + ∑ i, q i * sd (r i) (L i)
      + mix (fun a b => ∑ i, q i * (r i a * r i b + L i a b)) (fun a b => w a * w b + X a b)
      + 2 * σ * (det4 w + X 0 3 - X 1 2)
      + ((∑ i, q i * ca (r i) (L i) 0) * w 0 + (∑ i, q i * ca (r i) (L i) 1) * w 1 + (∑ i, q i * ca (r i) (L i) 2) * w 2
        + (∑ i, q i * ca (r i) (L i) 3) * w 3) := by
  have e : ∑ i, q i * sd (fun a => w a + r i a) (fun a b => X a b + L i a b) =
      (∑ i, q i) * sd w X + ∑ i, q i * sd (r i) (L i)
      + ∑ i, q i * mix (fun a b => r i a * r i b + L i a b) (fun a b => w a * w b + X a b)
      + (∑ i, q i * det4 (r i)) * (2 * (det4 w - (X 0 3 - X 1 2)))
      + (∑ i, q i * (L i 0 3 - L i 1 2)) * (-2 * (det4 w + X 0 3 - X 1 2))
      + ((∑ i, q i * ca (r i) (L i) 0) * w 0 + (∑ i, q i * ca (r i) (L i) 1) * w 1 + (∑ i, q i * ca (r i) (L i) 2) * w 2
        + (∑ i, q i * ca (r i) (L i) 3) * w 3)
      + ((∑ i, q i * r i 0) * ca w X 0 + (∑ i, q i * r i 1) * ca w X 1 + (∑ i, q i * r i 2) * ca w X 2
        + (∑ i, q i * r i 3) * ca w X 3) := by
    simp only [sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [sd_add]; ring
  rw [e, h1, hd, hs, hr, hr, hr, hr, mix_sum]; ring

/-- Two independent families of atoms. -/
theorem mean_two {ι κ : Type*} [Fintype ι] [Fintype κ] (q : ι → ℝ) (r : ι → Fin 4 → ℝ) (L : ι → Fin 4 → Fin 4 → ℝ) (σ : ℝ)
    (h1 : ∑ i, q i = 1) (hr : ∀ a, ∑ i, q i * r i a = 0) (hd : ∑ i, q i * det4 (r i) = 0)
    (hs : ∑ i, q i * (L i 0 3 - L i 1 2) = -σ)
    (q' : κ → ℝ) (r' : κ → Fin 4 → ℝ) (L' : κ → Fin 4 → Fin 4 → ℝ) (σ' : ℝ)
    (h1' : ∑ j, q' j = 1) (hr' : ∀ a, ∑ j, q' j * r' j a = 0) (hd' : ∑ j, q' j * det4 (r' j) = 0)
    (hs' : ∑ j, q' j * (L' j 0 3 - L' j 1 2) = -σ') (z : Fin 4 → ℝ) :
    ∑ j, q' j * ∑ i, q i * sd (fun a => (z a + r' j a) + r i a) (fun a b => L' j a b + L i a b) =
      ∑ i, q i * sd (fun a => z a + r i a) (L i) + ∑ j, q' j * sd (fun a => z a + r' j a) (L' j) - det4 z ^ 2
      + mix (fun a b => ∑ i, q i * (r i a * r i b + L i a b)) (fun a b => ∑ j, q' j * (r' j a * r' j b + L' j a b))
      - 2 * σ * σ' := by
  have hF := mean_sd q r L σ h1 hr hd hs z fun _ _ => 0
  simp only [zero_add] at hF
  rw [hF]
  simp only [mean_sd q r L σ h1 hr hd hs]
  set Q := fun a b => ∑ i, q i * (r i a * r i b + L i a b)
  set F := ∑ i, q i * sd (r i) (L i)
  set l0 := ∑ i, q i * ca (r i) (L i) 0
  set l1 := ∑ i, q i * ca (r i) (L i) 1
  set l2 := ∑ i, q i * ca (r i) (L i) 2
  set l3 := ∑ i, q i * ca (r i) (L i) 3
  have e : ∀ j, q' j * (sd (fun a => z a + r' j a) (L' j) + F + mix Q (fun a b => (z a + r' j a) * (z b + r' j b) + L' j a b)
      + 2 * σ * (det4 (fun a => z a + r' j a) + L' j 0 3 - L' j 1 2)
      + (l0 * (z 0 + r' j 0) + l1 * (z 1 + r' j 1) + l2 * (z 2 + r' j 2) + l3 * (z 3 + r' j 3))) =
      q' j * sd (fun a => z a + r' j a) (L' j)
      + q' j * (F + mix Q (fun a b => z a * z b) + 2 * σ * det4 z + (l0 * z 0 + l1 * z 1 + l2 * z 2 + l3 * z 3))
      + q' j * mix (fun a b => r' j a * r' j b + L' j a b) Q
      + q' j * det4 (r' j) * (2 * σ) + q' j * (L' j 0 3 - L' j 1 2) * (2 * σ)
      + q' j * r' j 0 * (l0 + 2 * σ * z 3 + 2 * (Q 3 3 * z 0 + Q 0 3 * z 3 - Q 2 3 * z 1 - Q 1 3 * z 2))
      + q' j * r' j 1 * (l1 - 2 * σ * z 2 + 2 * (Q 2 2 * z 1 + Q 1 2 * z 2 - Q 2 3 * z 0 - Q 0 2 * z 3))
      + q' j * r' j 2 * (l2 - 2 * σ * z 1 + 2 * (Q 1 1 * z 2 + Q 1 2 * z 1 - Q 0 1 * z 3 - Q 1 3 * z 0))
      + q' j * r' j 3 * (l3 + 2 * σ * z 0 + 2 * (Q 0 0 * z 3 + Q 0 3 * z 0 - Q 0 1 * z 2 - Q 0 2 * z 1)) := by
    intro j; simp only [mix, det4]; ring
  rw [sum_congr rfl fun j _ => e j]
  simp only [sum_add_distrib, ← sum_mul]
  rw [h1', hd', hs', hr', hr', hr', hr', mix_sum, mix_comm _ Q]
  have e0 : sd z (fun _ _ => 0) = det4 z ^ 2 := by simp only [sd, sdet, det4]; ring
  rw [e0]
  simp only [add_zero, sub_zero]
  ring

/-! ## The gap in logarithmic coordinates, for `T 14 = 1` -/

/-- The table with the edges between the ends divided out; additive under the product. -/
noncomputable def kap (T : Tab) : Fin 14 → ℝ :=
  ![
    T 0 - T 1 * T 11 - T 1 * T 12 - T 1 * T 13 - T 2 * T 7 - T 2 * T 10 - T 2 * T 13 - T 3 * T 7 - T 3 * T 10 -
      T 3 * T 11 - T 3 * T 12 - T 4 * T 5 - T 4 * T 6 + 2 * T 4 * T 7 * T 11 + 2 * T 4 * T 7 * T 12 + 2 * T 4 *
      T 7 * T 13 - T 4 * T 8 - T 4 * T 9 + 2 * T 4 * T 10 * T 11 + 2 * T 4 * T 10 * T 12 + 2 * T 4 * T 10 * T
      13 + 2 * T 4 * T 11 * T 13 + 2 * T 4 * T 12 * T 13 - T 5 * T 10 - T 5 * T 12 - T 6 * T 10 - T 6 * T 11 -
      T 6 * T 13 - T 7 * T 8 - T 7 * T 9 + 2 * T 7 * T 10 * T 11 + 2 * T 7 * T 10 * T 12 + 2 * T 7 * T 10 * T
      13 + 2 * T 7 * T 11 * T 12 + 2 * T 7 * T 12 * T 13 - T 8 * T 12 - T 8 * T 13 - T 9 * T 11 + 2 * T 10 * T
      11 * T 12 + 2 * T 10 * T 11 * T 13 + 2 * T 11 * T 12 * T 13,
    T 1 - T 4 * T 7 - T 4 * T 10 - T 7 * T 10,
    T 2 - T 4 * T 11 - T 4 * T 12 - T 11 * T 12,
    T 3 - T 4 * T 13,
    T 4,
    T 5 - T 7 * T 11 - T 7 * T 13 - T 11 * T 13,
    T 6 - T 7 * T 12,
    T 7,
    T 8 - T 10 * T 11,
    T 9 - T 10 * T 12 - T 10 * T 13 - T 12 * T 13,
    T 10,
    T 11,
    T 12,
    T 13]

/-- Quadratic part of the gap in `z = E + cr T`. -/
noncomputable def B0 (k : Fin 14 → ℝ) : Fin 4 → Fin 4 → ℝ := !![-k 2 - k 3 - k 8 - k 9 + k 12, -k 3 - k 9, -k 2 - k 3, k 6 - k 3;
    -k 3 - k 9, -k 1 - k 3 - k 6 - k 9 + k 10, k 8 - k 3, -k 1 - k 3;
    -k 2 - k 3, k 8 - k 3, -k 2 - k 3 - k 5 - k 6 + k 11, -k 3 - k 5;
    k 6 - k 3, -k 1 - k 3, -k 3 - k 5, -k 1 - k 3 - k 5 - k 8 + k 7]

/-- Constant part. -/
noncomputable def A0 (k : Fin 14 → ℝ) : ℝ :=
  -k 0 + k 1 * k 5 + k 1 * k 6 + k 1 * k 8 + k 1 * k 9 - k 1 * k 11 - k 1 * k 12 + k 2 * k 5 + k 2 * k 6 - k 2
      * k 7 + k 2 * k 8 + k 2 * k 9 - k 2 * k 10 - k 3 * k 7 - k 3 * k 10 - k 3 * k 11 - k 3 * k 12 - k 3 + k 5
      * k 6 + k 5 * k 8 - k 5 * k 10 - k 5 * k 12 + k 6 ^ 2 + 2 * k 6 * k 8 + k 6 * k 9 - k 6 * k 10 - k 6 * k
      11 + k 6 - k 7 * k 8 - k 7 * k 9 + k 7 * k 12 + k 8 ^ 2 + k 8 * k 9 - k 8 * k 12 + k 8 - k 9 * k 11 + k
      10 * k 11

noncomputable def Gf (k : Fin 14 → ℝ) (z : Fin 4 → ℝ) : ℝ :=
  qf (B0 k) z + (k 6 + k 8 - k 0 - k 3) * (z 0 + z 1 + z 2 + z 3) + A0 k + det4 z ^ 2

set_option maxHeartbeats 2000000 in
theorem QE_eq_Gf (T : Tab) (h : T 14 = 1) (E : Fin 4 → ℝ) : QE E T = Gf (kap T) fun a => E a + cr T a := by
  simp only [QE, Gf, qf, B0, A0, kap, cr, det4, h, Matrix.cons_val, Matrix.of_apply]
  ring

set_option maxHeartbeats 2000000 in
theorem kap_tmul (T S : Tab) (h : T 14 = 1) (h' : S 14 = 1) : kap (tmul T S) = fun i => kap T i + kap S i := by
  rw [tmul_eq]
  funext i
  fin_cases i <;> simp only [kap, h, h', Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

theorem cr_tmul (T S : Tab) (h : T 14 = 1) (h' : S 14 = 1) (a : Fin 4) : cr (tmul T S) a = cr T a + cr S a := by
  rw [tmul_eq]
  fin_cases a <;> simp only [cr, h, h', Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

theorem sg_eq (T : Tab) (h : T 14 = 1) : sg T = kap T 6 - kap T 8 := by
  simp only [sg, kap, h, Matrix.cons_val]; ring

theorem Gf_add (k l : Fin 14 → ℝ) (z : Fin 4 → ℝ) : Gf (fun i => k i + l i) z = Gf k z + Gf l z - det4 z ^ 2
    + mix (B0 k) (B0 l) - 2 * (k 6 - k 8) * (l 6 - l 8) := by
  simp only [Gf, qf, B0, A0, mix, det4, Matrix.cons_val, Matrix.of_apply]
  ring

/-! ## Comparison of the quadratic parts -/

/-- `P Q P`. -/
def flip (Q : Fin 4 → Fin 4 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  !![Q 3 3, -Q 2 3, -Q 1 3, Q 0 3; -Q 2 3, Q 2 2, Q 1 2, -Q 0 2; -Q 1 3, Q 1 2, Q 1 1, -Q 0 1; Q 0 3, -Q 0 2, -Q 0 1, Q 0 0]

theorem qf_flip (Q : Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) : qf (flip Q) x = qf Q ![x 3, -x 2, -x 1, x 0] := by
  simp only [qf, flip, Matrix.cons_val, Matrix.of_apply]; ring

/-- `B0 - P Q P - σ P`. -/
noncomputable def rem (k : Fin 14 → ℝ) (Q : Fin 4 → Fin 4 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  fun a b => B0 k a b - flip Q a b - (if a = 0 ∧ b = 3 then k 6 - k 8 else if a = 1 ∧ b = 2 then -(k 6 - k 8) else 0)

theorem qf_rem (k : Fin 14 → ℝ) (Q : Fin 4 → Fin 4 → ℝ) (z : Fin 4 → ℝ) : qf (rem k Q) z =
    qf (B0 k) z - mix Q (fun a b => z a * z b) - 2 * (k 6 - k 8) * det4 z := by
  simp [qf, rem, flip, mix, det4]; ring

theorem mix_rem (k l : Fin 14 → ℝ) (Q Q' : Fin 4 → Fin 4 → ℝ) (hQ : Q 0 3 - Q 1 2 = -(k 6 - k 8))
    (hQ' : Q' 0 3 - Q' 1 2 = -(l 6 - l 8)) : mix (B0 k) (B0 l) = mix Q Q' + mix (rem k Q) (rem l Q')
      + mix (flip Q) (rem l Q') + mix (rem k Q) (flip Q') := by
  have e1 : k 6 = k 8 - (Q 0 3 - Q 1 2) := by linarith
  have e2 : l 6 = l 8 - (Q' 0 3 - Q' 1 2) := by linarith
  simp [mix, rem, flip, B0]
  rw [e1, e2]; ring

/-- The leading coefficient of a nonnegative quadratic polynomial. -/
theorem lead_nonneg {a b c : ℝ} (h : ∀ t : ℝ, 0 ≤ a * t ^ 2 + b * t + c) : 0 ≤ a := by
  by_contra hn
  have ha : 0 < -a := by linarith
  have hc : 0 ≤ c := by have := h 0; simpa using this
  set t := 1 + c / (-a) with ht
  have h1 := h t
  have h2 := h (-t)
  have h3 : 1 ≤ t := by rw [ht]; have := div_nonneg hc ha.le; linarith
  have h4 : t ≤ t ^ 2 := by nlinarith
  have h5 : -a * t = -a + c := by
    have ha' : a ≠ 0 := by intro h0; rw [h0] at ha; simp at ha
    rw [ht]; field_simp; ring
  nlinarith [mul_le_mul_of_nonneg_left h4 ha.le]

/-- The remainder is positive semidefinite. -/
theorem rem_nonneg {k : Fin 14 → ℝ} {Q : Fin 4 → Fin 4 → ℝ} {F l0 l1 l2 l3 : ℝ}
    (h : ∀ z : Fin 4 → ℝ, det4 z ^ 2 + F + mix Q (fun a b => z a * z b) + 2 * (k 6 - k 8) * det4 z
      + (l0 * z 0 + l1 * z 1 + l2 * z 2 + l3 * z 3) ≤ Gf k z) (z : Fin 4 → ℝ) : 0 ≤ qf (rem k Q) z := by
  refine lead_nonneg (b := (k 6 + k 8 - k 0 - k 3) * (z 0 + z 1 + z 2 + z 3) - (l0 * z 0 + l1 * z 1 + l2 * z 2 + l3 * z 3))
    (c := A0 k - F) fun t => ?_
  have h1 := h fun a => t * z a
  rw [← sub_nonneg] at h1
  refine h1.trans_eq ?_
  rw [qf_rem]
  simp only [Gf, qf, mix, det4]; ring

/-! ## The theorem -/

theorem Cert.smul {T : Tab} (h : Cert T) {c : ℝ} (hc : 0 < c) : Cert (c • T) := by
  obtain ⟨h0, ι, _, q, R, L, hq, h1, hL, hR, hd, hs, hE⟩ := h
  have hne : T 14 ≠ 0 := h0.ne'
  have hcr : ∀ a, cr (c • T) a = c * cr T a := by
    intro a; fin_cases a <;> simp [cr]
  refine ⟨by simp only [Pi.smul_apply, smul_eq_mul]; positivity, ι, _, q, R, L, hq, h1, hL, fun a => ?_, ?_, ?_, fun E => ?_⟩
  · rw [hR, hcr]; simp only [Pi.smul_apply, smul_eq_mul]; field_simp
  · rw [hd]; simp only [det4, hcr, Pi.smul_apply, smul_eq_mul]; field_simp
  · rw [hs]; simp only [sg, Pi.smul_apply, smul_eq_mul]; field_simp
  · have e : QE E (c • T) = c ^ 2 * QE E T := by simp only [QE, Pi.smul_apply, smul_eq_mul]; ring
    rw [e]; simp only [Pi.smul_apply, smul_eq_mul]
    have := mul_le_mul_of_nonneg_left (hE E) (sq_nonneg c)
    refine le_trans (le_of_eq ?_) this
    ring

theorem mean_det {ι : Type*} [Fintype ι] (q : ι → ℝ) (r : ι → Fin 4 → ℝ) (h1 : ∑ i, q i = 1)
    (hr : ∀ a, ∑ i, q i * r i a = 0) (hd : ∑ i, q i * det4 (r i) = 0) (w : Fin 4 → ℝ) :
    ∑ i, q i * det4 (fun a => w a + r i a) = det4 w := by
  have e : ∀ i, q i * det4 (fun a => w a + r i a) = q i * det4 w + q i * det4 (r i)
      + (q i * r i 0 * w 3 + q i * r i 3 * w 0 - q i * r i 1 * w 2 - q i * r i 2 * w 1) := by
    intro i; simp only [det4]; ring
  rw [sum_congr rfl fun i _ => e i]
  simp only [sum_sub_distrib, sum_add_distrib, ← sum_mul, hr, h1, hd]; ring

/-- The second moments of centred atoms: form nonnegative, value of the entries 03 and 12. -/
theorem second_moment {ι : Type*} [Fintype ι] (q : ι → ℝ) (r : ι → Fin 4 → ℝ) (L : ι → Matrix (Fin 4) (Fin 4) ℝ) {σ : ℝ}
    (hq : ∀ i, 0 ≤ q i) (hL : ∀ i, (L i).PosSemidef) (hd : ∑ i, q i * det4 (r i) = 0)
    (hs : ∑ i, q i * (L i 0 3 - L i 1 2) = -σ) :
    (∀ x, 0 ≤ qf (fun a b => ∑ i, q i * (r i a * r i b + L i a b)) x) ∧
      ∑ i, q i * (r i 0 * r i 3 + L i 0 3) - ∑ i, q i * (r i 1 * r i 2 + L i 1 2) = -σ := by
  constructor
  · intro x
    have e : qf (fun a b => ∑ i, q i * (r i a * r i b + L i a b)) x =
        ∑ i, q i * ((r i 0 * x 0 + r i 1 * x 1 + r i 2 * x 2 + r i 3 * x 3) ^ 2 + qf (L i) x) := by
      simp only [qf, sum_mul, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [e]
    exact sum_nonneg fun i _ => mul_nonneg (hq i) (add_nonneg (sq_nonneg _) (qf_nonneg (hL i) x))
  · rw [← hs, ← sum_sub_distrib, ← sub_eq_zero, ← sum_sub_distrib, ← hd]
    exact sum_congr rfl fun i _ => by simp only [det4]; ring

/-- The remainder of a certificate is positive semidefinite. -/
theorem rem_of_centred {ι : Type*} [Fintype ι] (q : ι → ℝ) (r : ι → Fin 4 → ℝ) (L : ι → Matrix (Fin 4) (Fin 4) ℝ)
    (k : Fin 14 → ℝ) (h1 : ∑ i, q i = 1) (hr : ∀ a, ∑ i, q i * r i a = 0) (hd : ∑ i, q i * det4 (r i) = 0)
    (hs : ∑ i, q i * (L i 0 3 - L i 1 2) = -(k 6 - k 8))
    (hE : ∀ z : Fin 4 → ℝ, ∑ i, q i * sd (fun a => z a + r i a) (L i) ≤ Gf k z) (x : Fin 4 → ℝ) :
    0 ≤ qf (rem k fun a b => ∑ i, q i * (r i a * r i b + L i a b)) x := by
  refine rem_nonneg (F := ∑ i, q i * sd (r i) (L i)) (l0 := ∑ i, q i * ca (r i) (L i) 0) (l1 := ∑ i, q i * ca (r i) (L i) 1)
    (l2 := ∑ i, q i * ca (r i) (L i) 2) (l3 := ∑ i, q i * ca (r i) (L i) 3) (fun z => ?_) x
  have h := mean_sd q r (fun i => L i) _ h1 hr hd hs z fun _ _ => 0
  simp only [zero_add, add_zero, sub_zero] at h
  have e0 : sd z (fun _ _ => 0) = det4 z ^ 2 := by simp only [sd, sdet, det4]; ring
  rw [e0] at h
  rw [← h]; exact hE z

/-- What a certificate gives for `T 14 = 1`, with centred atoms. -/
theorem Cert.centred {T : Tab} (h : Cert T) (h14 : T 14 = 1) : ∃ (ι : Type) (_ : Fintype ι) (q : ι → ℝ) (r : ι → Fin 4 → ℝ)
    (L : ι → Matrix (Fin 4) (Fin 4) ℝ), (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧ (∀ i, (L i).PosSemidef) ∧
      (∀ a, ∑ i, q i * r i a = 0) ∧ ∑ i, q i * det4 (r i) = 0 ∧
      ∑ i, q i * (L i 0 3 - L i 1 2) = -(kap T 6 - kap T 8) ∧
      ∀ z : Fin 4 → ℝ, ∑ i, q i * sd (fun a => z a + r i a) (L i) ≤ Gf (kap T) z := by
  obtain ⟨-, ι, _, q, R, L, hq, h1, hL, hR, hd, hs, hE⟩ := h
  rw [h14] at hd hE
  simp only [h14, div_one] at hR
  refine ⟨ι, _, q, fun i a => R i a - cr T a, L, hq, h1, hL, fun a => ?_, ?_, by rw [hs, sg_eq T h14], fun z => ?_⟩
  · simp only [mul_sub, sum_sub_distrib, ← sum_mul, hR, h1]; ring
  · have e : ∀ i, q i * det4 (fun a => R i a - cr T a) = q i * det4 (R i) + q i * det4 (cr T)
        - (q i * R i 0 * cr T 3 + q i * R i 3 * cr T 0 - q i * R i 1 * cr T 2 - q i * R i 2 * cr T 1) := by
      intro i; simp only [det4]; ring
    rw [sum_congr rfl fun i _ => e i]
    simp only [sum_sub_distrib, sum_add_distrib, ← sum_mul, hR, h1, hd]; simp only [det4]; ring
  · have h := hE fun a => z a - cr T a
    rw [QE_eq_Gf T h14] at h
    simp only [one_pow, one_mul, sub_add_cancel] at h
    refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) h
    congr 2; funext a; simp only [Pi.add_apply]; ring

theorem glue_one {T S : Tab} (hT : Cert T) (hS : Cert S) (h : T 14 = 1) (h' : S 14 = 1) : Cert (tmul T S) := by
  obtain ⟨ι, _, q, r, L, hq, h1, hL, hr, hd, hs, hE⟩ := hT.centred h
  obtain ⟨κ, _, q', r', L', hq', h1', hL', hr', hd', hs', hE'⟩ := hS.centred h'
  have h14 : tmul T S 14 = 1 := by rw [tmul_14, h, h', one_mul]
  have fub : ∀ f : ι → κ → ℝ, ∑ x : ι × κ, q x.1 * q' x.2 * f x.1 x.2 = ∑ j, q' j * ∑ i, q i * f i j := by
    intro f
    rw [Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  refine ⟨by rw [h14]; exact one_pos, ι × κ, inferInstance, fun x => q x.1 * q' x.2,
    fun x a => cr T a + cr S a + (r' x.2 a + r x.1 a), fun x => L' x.2 + L x.1, fun x => mul_nonneg (hq _) (hq' _), ?_,
    fun x => (hL' _).add (hL _), fun a => ?_, ?_, ?_, fun E => ?_⟩
  · have := fub fun _ _ => 1
    simp only [mul_one] at this; rw [this]; simp only [h1, mul_one, h1']
  · rw [fub fun i j => cr T a + cr S a + (r' j a + r i a), h14, div_one, cr_tmul T S h h']
    simp only [mul_add, sum_add_distrib, ← sum_mul, h1, hr, h1', one_mul, add_zero]
    rw [hr' a]; ring
  · rw [fub fun i j => det4 fun a => cr T a + cr S a + (r' j a + r i a), h14, one_pow, div_one]
    have e : ∀ j, ∑ i, q i * det4 (fun a => cr T a + cr S a + (r' j a + r i a)) = det4 fun a => cr T a + cr S a + r' j a := by
      intro j
      rw [← mean_det q r h1 hr hd fun a => cr T a + cr S a + r' j a]
      exact sum_congr rfl fun i _ => by simp only [add_assoc]
    simp only [e]
    rw [mean_det q' r' h1' hr' hd' fun a => cr T a + cr S a]
    congr 1; funext a; rw [cr_tmul T S h h']
  · rw [fub fun i j => (L' j + L i) 0 3 - (L' j + L i) 1 2, sg_eq _ h14, kap_tmul T S h h']
    have e : ∀ j, ∑ i, q i * ((L' j + L i) 0 3 - (L' j + L i) 1 2) = (L' j 0 3 - L' j 1 2) + -(kap T 6 - kap T 8) := by
      intro j
      rw [← hs, ← one_mul (L' j 0 3 - L' j 1 2), ← h1, sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by simp only [Matrix.add_apply]; ring
    simp only [e, mul_add, sum_add_distrib, hs', ← sum_mul, h1']; ring
  · rw [h14, one_pow, one_mul, QE_eq_Gf _ h14, kap_tmul T S h h', Gf_add]
    set z := fun a => E a + cr (tmul T S) a with hz
    have e : ∑ x : ι × κ, q x.1 * q' x.2 * sd (E + fun a => cr T a + cr S a + (r' x.2 a + r x.1 a)) (L' x.2 + L x.1) =
        ∑ j, q' j * ∑ i, q i * sd (fun a => (z a + r' j a) + r i a) (fun a b => L' j a b + L i a b) := by
      rw [fub fun i j => sd (E + fun a => cr T a + cr S a + (r' j a + r i a)) (L' j + L i)]
      refine sum_congr rfl fun j _ => ?_
      congr 1
      refine sum_congr rfl fun i _ => ?_
      have : (E + fun a => cr T a + cr S a + (r' j a + r i a)) = fun a => (z a + r' j a) + r i a := by
        funext a; simp only [hz, Pi.add_apply, cr_tmul T S h h']; ring
      rw [this]; rfl
    rw [e, mean_two q r (fun i => L i) _ h1 hr hd hs q' r' (fun j => L' j) _ h1' hr' hd' hs' z]
    have hQ := second_moment q r L hq hL hd hs
    have hQ' := second_moment q' r' L' hq' hL' hd' hs'
    have hN := rem_of_centred q r L (kap T) h1 hr hd hs hE
    have hN' := rem_of_centred q' r' L' (kap S) h1' hr' hd' hs' hE'
    rw [mix_rem (kap T) (kap S) (fun a b => ∑ i, q i * (r i a * r i b + L i a b))
      (fun a b => ∑ i, q' i * (r' i a * r' i b + L' i a b)) hQ.2 hQ'.2]
    have m1 := mix_nonneg' hN hN'
    have m2 := mix_nonneg' (fun x => by rw [qf_flip]; exact hQ.1 _) hN'
    have m3 := mix_nonneg' hN (fun x => by rw [qf_flip]; exact hQ'.1 _)
    have g1 := hE z
    have g2 := hE' z
    linarith

theorem glue_pf : glue_st := by
  intro T S hT hS
  have h1 : 0 < T 14 := hT.pos
  have h2 : 0 < S 14 := hS.pos
  have h := glue_one (hT.smul (inv_pos.2 h1)) (hS.smul (inv_pos.2 h2)) (by simp [h1.ne']) (by simp [h2.ne'])
  have h' := h.smul (mul_pos h1 h2)
  rw [tmul_smul', smul_smul] at h'
  have e : T 14 * S 14 * ((T 14)⁻¹ * (S 14)⁻¹) = 1 := by field_simp
  rwa [e, one_smul] at h'

end Stars
