import ThreeVertices.CubeStatements
import ThreeVertices.GluingStatements
import ThreeVertices.TableProduct
import ThreeVertices.GluingTheorem

/-!
# The merge identities (M1), (M2) and the change of frame (step 7 of `README.md`)

1. `qf_data`, `phf_data`: the forms `q` and `phi` of one data set as polynomials in `A, B, D, Y` and the vectors, by matrix
   algebra from `gS = cof B * K`.
2. `k1`, `k2`, `tS`, `t0` to `t5`: the parts of (M1) and (M2), sorted by the vectors that occur. In the frame
   `B₁ = diag(1, 1, b)` and `mga = b g` with `b + b² J² = 1` and `g (1 + J² k) = 1`; each identity lies in the ideal of these
   two relations, and the cofactors are given to `linear_combination`.
3. `comb`: (M2) from these parts, with every matrix opaque.
-/

open KGW KGW.PS ForestCorrelations Finset Matrix
open scoped Classical

namespace Three
universe u v
namespace IdentityAux

theorem cof_eq (M : M3) : cof M =
    !![M 1 1 * M 2 2 - M 1 2 * M 2 1, M 1 2 * M 2 0 - M 1 0 * M 2 2, M 1 0 * M 2 1 - M 1 1 * M 2 0;
       M 0 2 * M 2 1 - M 0 1 * M 2 2, M 0 0 * M 2 2 - M 0 2 * M 2 0, M 0 1 * M 2 0 - M 0 0 * M 2 1;
       M 0 1 * M 1 2 - M 0 2 * M 1 1, M 0 2 * M 1 0 - M 0 0 * M 1 2, M 0 0 * M 1 1 - M 0 1 * M 1 0] := by
  rw [cof, Matrix.adjugate_fin_three]
  ext i k; fin_cases i <;> fin_cases k <;> simp <;> ring

theorem mext {M N : M3} (h0 : M 0 0 = N 0 0) (h1 : M 0 1 = N 0 1) (h2 : M 0 2 = N 0 2) (h3 : M 1 0 = N 1 0) (h4 : M 1 1 = N 1 1)
    (h5 : M 1 2 = N 1 2) (h6 : M 2 0 = N 2 0) (h7 : M 2 1 = N 2 1) (h8 : M 2 2 = N 2 2) : M = N := by
  ext i k; fin_cases i <;> fin_cases k
  exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8]

theorem vext {v w : V3} (h0 : v 0 = w 0) (h1 : v 1 = w 1) (h2 : v 2 = w 2) : v = w := by
  ext i; fin_cases i
  exacts [h0, h1, h2]

/-- Expansion to coordinates. -/
local macro "xp" : tactic => `(tactic| simp only [det3, ip, S2of, cross_apply, dotProduct, mulVec, Fin.sum_univ_three,
  Matrix.trace, Matrix.diag_apply, cof_eq, Matrix.det_fin_three, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
  Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_fin_three, Pi.add_apply, Pi.sub_apply,
  Pi.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val', Matrix.cons_val_fin_one])

theorem cof_cof (P : M3) : cof (cof P) = P.det • P := by
  apply mext <;> xp <;> ring

section general
variable (a : ℝ) (A X S r M : M3) (ka : ℝ) (e₁ e₂ e₃ u₁ u₂ u₃ v₁ v₂ v₃ x y z : V3)

theorem det3_add : det3 (u₁ + v₁) (u₂ + v₂) (u₃ + v₃) = det3 u₁ u₂ u₃ +
    (crossProduct u₁ u₂ ⬝ᵥ v₃ + crossProduct u₂ u₃ ⬝ᵥ v₁ + crossProduct u₃ u₁ ⬝ᵥ v₂) +
    (u₁ ⬝ᵥ crossProduct v₂ v₃ + u₂ ⬝ᵥ crossProduct v₃ v₁ + u₃ ⬝ᵥ crossProduct v₁ v₂) + det3 v₁ v₂ v₃ := by
  xp; ring

theorem cross_tr : crossProduct (M.transpose *ᵥ x) (M.transpose *ᵥ y) ⬝ᵥ z = crossProduct x y ⬝ᵥ (cof M *ᵥ z) := by
  xp; ring

theorem det3_tr : det3 (M.transpose *ᵥ x) (M.transpose *ᵥ y) (M.transpose *ᵥ z) = M.det * det3 x y z := by
  xp; ring

theorem tr3 : crossProduct e₁ e₂ ⬝ᵥ (M *ᵥ e₃) + crossProduct e₂ e₃ ⬝ᵥ (M *ᵥ e₁) + crossProduct e₃ e₁ ⬝ᵥ (M *ᵥ e₂) =
    M.trace * det3 e₁ e₂ e₃ := by
  xp; ring

theorem ip_tr (hS : S.transpose = S) : ip (X * S) r = (r * S * X.transpose).trace := by
  rw [ip, Matrix.transpose_mul, hS, Matrix.trace_mul_comm, Matrix.mul_assoc]

theorem qf_free (hS : S.transpose = S) (e v e' v' : V3) :
    qf (A - X * S * X.transpose) S (e, X.transpose *ᵥ e + v) (e', X.transpose *ᵥ e' + v') =
      e ⬝ᵥ (A *ᵥ e') + e ⬝ᵥ ((X * S) *ᵥ v') + e' ⬝ᵥ ((X * S) *ᵥ v) + v ⬝ᵥ (S *ᵥ v') := by
  have t : ∀ (N : M3) (p q : V3), (N.transpose *ᵥ p) ⬝ᵥ q = p ⬝ᵥ (N *ᵥ q) := fun N p q => by
    rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
  have h1 : v ⬝ᵥ (S *ᵥ (X.transpose *ᵥ e')) = e' ⬝ᵥ (X *ᵥ (S *ᵥ v)) := by
    rw [← t S, hS, dotProduct_comm, t X]
  simp only [qf, Matrix.sub_mulVec, Matrix.mulVec_add, dotProduct_add, add_dotProduct, dotProduct_sub, t, h1,
    ← Matrix.mulVec_mulVec]
  ring

theorem phf_free (hS : S.transpose = S) :
    phf S r (a + ip (X * S) r - ka * X.det) ka (e₁, X.transpose *ᵥ e₁ + v₁) (e₂, X.transpose *ᵥ e₂ + v₂) (e₃, X.transpose *ᵥ e₃ + v₃) =
    a * det3 e₁ e₂ e₃ + ka * det3 v₁ v₂ v₃ + (crossProduct e₁ e₂ ⬝ᵥ ((ka • cof X - r * S) *ᵥ v₃) +
      crossProduct e₂ e₃ ⬝ᵥ ((ka • cof X - r * S) *ᵥ v₁) + crossProduct e₃ e₁ ⬝ᵥ ((ka • cof X - r * S) *ᵥ v₂)) +
    ((ka • X).transpose *ᵥ e₁ ⬝ᵥ crossProduct v₂ v₃ + (ka • X).transpose *ᵥ e₂ ⬝ᵥ crossProduct v₃ v₁ + (ka • X).transpose *ᵥ e₃ ⬝ᵥ crossProduct v₁ v₂) := by
  have h := tr3 (r * S * X.transpose) e₁ e₂ e₃
  rw [← ip_tr X S r hS] at h
  simp only [phf, det3_add, det3_tr, cross_tr, Matrix.sub_mulVec, Matrix.mulVec_add, dotProduct_add, dotProduct_sub,
    Matrix.smul_mulVec, Matrix.transpose_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, ← Matrix.mulVec_mulVec] at h ⊢
  linear_combination -h

end general

theorem cof_smul (c : ℝ) (M : M3) : cof (c • M) = c ^ 2 • cof M := by
  rw [cof, Matrix.adjugate_smul]; simp [cof]

theorem cof_symm {M : M3} (h : M.transpose = M) : cof M = M.adjugate := by
  rw [cof, Matrix.adjugate_transpose, h]

theorem cof_one_add (j b : V3) : cof (1 + Matrix.vecMulVec j b) = (1 + j ⬝ᵥ b) • 1 - Matrix.vecMulVec b j := by
  apply mext <;> xp <;> ring

theorem det_one_add (j b : V3) : (1 + Matrix.vecMulVec j b : M3).det = 1 + j ⬝ᵥ b := by
  xp; ring

theorem gDl_fac (d : Dat) (j : V3) : d.gDl j = d.B * (1 + Matrix.vecMulVec j (d.B *ᵥ j)) := by
  rw [Dat.gDl, Matrix.mul_add, Matrix.mul_one, Matrix.mul_vecMulVec]

/-- `K = α 1 - (B j) jᵀ`. -/
def Kd (d : Dat) (j : V3) : M3 := d.gal j • 1 - Matrix.vecMulVec (d.B *ᵥ j) j

theorem Kd_mulVec (d : Dat) (j v : V3) : Kd d j *ᵥ v = d.gal j • v - (j ⬝ᵥ v) • (d.B *ᵥ j) := by
  rw [Kd, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec]
  simp

theorem gS_eq (d : Dat) (j : V3) : d.gS j = cof d.B * Kd d j := by
  rw [Dat.gS, gDl_fac, cof_mul, cof_one_add]; rfl

theorem gka_eq (d : Dat) (j : V3) : d.gka j = d.gal j * d.B.det := by
  rw [Dat.gka, gDl_fac, Matrix.det_mul, det_one_add, mul_comm]; rfl

section data
variable (d : Dat) (j : V3) (hB : d.B.transpose = d.B) (hd : d.B.det ≠ 0)
include hB hd

omit hd in
theorem gS_symm : (d.gS j).transpose = d.gS j := by
  have h : (d.gDl j).transpose = d.gDl j := by
    rw [Dat.gDl, Matrix.transpose_add, hB, Matrix.transpose_vecMulVec]
  rw [Dat.gS, cof, Matrix.transpose_transpose, Matrix.adjugate_transpose, h]

omit hd in
theorem mul_cof : d.B * cof d.B = d.B.det • 1 := by
  rw [cof_symm hB, Matrix.mul_adjugate]

omit hd in
theorem cof_mulB : cof d.B * d.B = d.B.det • 1 := by
  rw [cof_symm hB, Matrix.adjugate_mul]

theorem XS : d.gX * d.gS j = d.D * Kd d j := by
  rw [gS_eq, Dat.gX, Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.mul_assoc d.B, mul_cof d hB, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hd, one_smul]

omit hB in
theorem coefB : d.gka j • d.gX = d.gal j • (d.D * d.B) := by
  rw [gka_eq, Dat.gX, smul_smul, mul_assoc, mul_inv_cancel₀ hd, mul_one]

theorem coefA : d.gka j • cof d.gX - d.gr * d.gS j = cof d.D * Matrix.vecMulVec j j - d.Y * Kd d j := by
  have h1 : d.gr * d.gS j = d.B.det⁻¹ • (cof d.D * cof d.B * Kd d j) + d.Y * Kd d j := by
    rw [gS_eq, Dat.gr, Matrix.smul_mul, Matrix.add_mul, Matrix.mul_assoc d.Y, ← Matrix.mul_assoc d.B, mul_cof d hB,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, smul_add, smul_smul, inv_mul_cancel₀ hd, one_smul, Matrix.mul_assoc]
  have h2 : cof d.B * Kd d j = d.gal j • cof d.B - d.B.det • Matrix.vecMulVec j j := by
    rw [Kd, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_vecMulVec, Matrix.mulVec_mulVec, cof_mulB d hB,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_vecMulVec]
  have h3 : d.gka j • cof d.gX = (d.B.det⁻¹ * d.gal j) • (cof d.D * cof d.B) := by
    rw [gka_eq, Dat.gX, cof_smul, cof_mul, smul_smul]; congr 1; field_simp
  rw [h1, h3, Matrix.mul_assoc, h2, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, smul_sub, smul_smul, smul_smul,
    inv_mul_cancel₀ hd, one_smul]
  abel

/-- The form `q` of a data set, without denominators. -/
theorem qf_data (e v e' v' : V3) :
    qf (d.gU j) (d.gS j) (e, d.gX.transpose *ᵥ e + v) (e', d.gX.transpose *ᵥ e' + v') =
      e ⬝ᵥ (d.A *ᵥ e') + e ⬝ᵥ (d.D *ᵥ (Kd d j *ᵥ v')) + e' ⬝ᵥ (d.D *ᵥ (Kd d j *ᵥ v)) + v ⬝ᵥ (d.gS j *ᵥ v') := by
  rw [Dat.gU, qf_free _ _ _ (gS_symm d j hB), XS d j hB hd, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- The form `phi` of a data set, without denominators. -/
theorem phf_data (e₁ e₂ e₃ v₁ v₂ v₃ : V3) :
    phf (d.gS j) d.gr (d.gh j) (d.gka j) (e₁, d.gX.transpose *ᵥ e₁ + v₁) (e₂, d.gX.transpose *ᵥ e₂ + v₂)
      (e₃, d.gX.transpose *ᵥ e₃ + v₃) =
    d.a * det3 e₁ e₂ e₃ + d.gal j * d.B.det * det3 v₁ v₂ v₃ +
    ((crossProduct (d.D.transpose *ᵥ e₁) (d.D.transpose *ᵥ e₂) ⬝ᵥ j) * (j ⬝ᵥ v₃) +
     (crossProduct (d.D.transpose *ᵥ e₂) (d.D.transpose *ᵥ e₃) ⬝ᵥ j) * (j ⬝ᵥ v₁) +
     (crossProduct (d.D.transpose *ᵥ e₃) (d.D.transpose *ᵥ e₁) ⬝ᵥ j) * (j ⬝ᵥ v₂)) -
    (crossProduct e₁ e₂ ⬝ᵥ (d.Y *ᵥ (Kd d j *ᵥ v₃)) + crossProduct e₂ e₃ ⬝ᵥ (d.Y *ᵥ (Kd d j *ᵥ v₁)) +
      crossProduct e₃ e₁ ⬝ᵥ (d.Y *ᵥ (Kd d j *ᵥ v₂))) +
    d.gal j * ((d.D.transpose *ᵥ e₁) ⬝ᵥ (d.B *ᵥ crossProduct v₂ v₃) + (d.D.transpose *ᵥ e₂) ⬝ᵥ (d.B *ᵥ crossProduct v₃ v₁) +
      (d.D.transpose *ᵥ e₃) ⬝ᵥ (d.B *ᵥ crossProduct v₁ v₂)) := by
  have t : ∀ e v : V3, (d.gka j • d.gX).transpose *ᵥ e ⬝ᵥ v = d.gal j * ((d.D.transpose *ᵥ e) ⬝ᵥ (d.B *ᵥ v)) := fun e v => by
    rw [coefB d j hd, Matrix.transpose_smul, Matrix.transpose_mul, hB, Matrix.smul_mulVec, smul_dotProduct,
      ← Matrix.mulVec_mulVec, smul_eq_mul, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hB]
  have u : ∀ x y v : V3, crossProduct x y ⬝ᵥ ((cof d.D * Matrix.vecMulVec j j - d.Y * Kd d j) *ᵥ v) =
      (crossProduct (d.D.transpose *ᵥ x) (d.D.transpose *ᵥ y) ⬝ᵥ j) * (j ⬝ᵥ v) - crossProduct x y ⬝ᵥ (d.Y *ᵥ (Kd d j *ᵥ v)) := fun x y v => by
    rw [cross_tr, Matrix.sub_mulVec, dotProduct_sub, Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec v (cof d.D), Matrix.vecMulVec_mulVec]
    congr 1
    simp [Matrix.mulVec_smul, dotProduct_smul, mul_comm]
  rw [Dat.gh, phf_free _ _ _ _ _ _ _ _ _ _ _ (gS_symm d j hB), coefA d j hB hd]
  simp only [t, u]
  rw [gka_eq]
  ring

end data

def sy (p o r q s k : ℝ) : M3 := !![p, o, r; o, q, s; r, s, k]
def dg (b : ℝ) : M3 := !![1, 0, 0; 0, 1, 0; 0, 0, b]
def jv (J : ℝ) : V3 := ![0, 0, J]
/-- `B + (B j)(B j)ᵀ`. -/
def rh (B : M3) (J : ℝ) : M3 := B + Matrix.vecMulVec (B *ᵥ jv J) (B *ᵥ jv J)
def jrj (B : M3) (J : ℝ) : ℝ := jv J ⬝ᵥ (rh B J *ᵥ jv J)
/-- `mpi₁`, `mpi₂` with `mga = b g`. -/
def p1 (b g J : ℝ) (B : M3) (v : V3) : V3 :=
  (1 + b * g * jrj B J) • v - (b * g * (jv J ⬝ᵥ v)) • (rh B J *ᵥ jv J)
def p2 (b g J : ℝ) (v : V3) : V3 := (1 + b * g * (jv J ⬝ᵥ jv J)) • v - (b * g * (jv J ⬝ᵥ v)) • jv J
def al (B : M3) (J : ℝ) : ℝ := 1 + jv J ⬝ᵥ (B *ᵥ jv J)
def Tht (b g J : ℝ) (B : M3) : ℝ := 1 - (b * g) ^ 2 * (jv J ⬝ᵥ jv J) * jrj B J
def Lm (B : M3) (J : ℝ) : ℝ := jv J ⬝ᵥ ((rh B J * S2of (rh B J)) *ᵥ jv J)
def kv (B : M3) (J : ℝ) (v : V3) : V3 := al B J • v - (jv J ⬝ᵥ v) • (B *ᵥ jv J)

local macro "xq" : tactic => `(tactic| simp only [kv, Lm, Tht, al, p1, p2, jrj, rh, jv, dg, sy, det3, ip, S2of, cross_apply, dotProduct,
  mulVec, Fin.sum_univ_three,
  Matrix.trace, Matrix.diag_apply, cof_eq, Matrix.det_fin_three, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
  Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_fin_three, Pi.add_apply, Pi.sub_apply,
  Pi.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val', Matrix.cons_val_fin_one])

section types
variable {b g J p o r q s k : ℝ} (hb : b + b ^ 2 * J ^ 2 = 1) (hg : g * (1 + J ^ 2 * k) = 1)
include hb hg

theorem t0 (x y : V3) : jv J ⬝ᵥ crossProduct (cof (dg b) *ᵥ x) (cof (sy p o r q s k) *ᵥ y) =
    b * g * (jv J ⬝ᵥ crossProduct x (cof (rh (sy p o r q s k) J) *ᵥ y)) := by
  xq
  linear_combination (0) * hb + (J*b*k*o*x 0*y 0 - J*b*k*o*x 1*y 1 - J*b*k*p*x 0*y 1 + J*b*k*q*x 1*y 0 - J*b*o*r*x 0*y 2 + J*b*o*s*x 1*y 2 + J*b*p*s*x 0*y 2 - J*b*q*r*x 1*y 2 + J*b*r^2*x 0*y 1 - J*b*r*s*x 0*y 0 + J*b*r*s*x 1*y 1 - J*b*s^2*x 1*y 0) * hg

theorem t1 (x : V3) : al (dg b + sy p o r q s k) J * ((cof (dg b) *ᵥ x) ⬝ᵥ ((dg b + sy p o r q s k) *ᵥ jv J)) =
    al (dg b) J * (1 + b * g * jrj (sy p o r q s k) J) ^ 2 * ((cof (dg b) *ᵥ x) ⬝ᵥ (dg b *ᵥ jv J)) +
      Tht b g J (sy p o r q s k) * ((rh (sy p o r q s k) J *ᵥ jv J) ⬝ᵥ x) := by
  xq
  linear_combination (-J^9*b^2*g^2*k^4*x 2 - 2*J^7*b^2*g^2*k^3*x 2 + J^7*g^2*k^3*r*x 0 + J^7*g^2*k^3*s*x 1 - J^5*b^2*g^2*k^2*x 2 - 2*J^5*b*g*k^2*x 2 + 2*J^5*g^2*k^2*r*x 0 + 2*J^5*g^2*k^2*s*x 1 - 2*J^3*b*g*k*x 2 + J^3*g^2*k*r*x 0 + J^3*g^2*k*s*x 1 + J*r*x 0 + J*s*x 1) * hb + (-J^5*b*g*k^2*r*x 0 - J^5*b*g*k^2*s*x 1 + J^5*g*k^2*r*x 0 + J^5*g*k^2*s*x 1 - J^3*b*g*k*r*x 0 - J^3*b*g*k*s*x 1 - J^3*b*k*r*x 0 - J^3*b*k*s*x 1 - 2*J^3*b*k*x 2 + J^3*g*k*r*x 0 + J^3*g*k*s*x 1 + J^3*k*r*x 0 + J^3*k*s*x 1) * hg

theorem t2 (y : V3) : al (dg b + sy p o r q s k) J * ((cof (sy p o r q s k) *ᵥ y) ⬝ᵥ ((dg b + sy p o r q s k) *ᵥ jv J)) =
    al (sy p o r q s k) J * (1 + b * g * (jv J ⬝ᵥ jv J)) ^ 2 * ((cof (sy p o r q s k) *ᵥ y) ⬝ᵥ (sy p o r q s k *ᵥ jv J)) +
      Tht b g J (sy p o r q s k) * ((cof (rh (sy p o r q s k) J) *ᵥ jv J) ⬝ᵥ y) := by
  xq
  linear_combination (J^7*g^2*k^3*o*r*y 1 + J^7*g^2*k^3*o*s*y 0 - J^7*g^2*k^3*p*s*y 1 - J^7*g^2*k^3*q*r*y 0 - 2*J^7*g^2*k^2*o*r*s*y 2 + J^7*g^2*k^2*p*s^2*y 2 + J^7*g^2*k^2*q*r^2*y 2 + 2*J^5*g^2*k^2*o*r*y 1 + 2*J^5*g^2*k^2*o*s*y 0 - 2*J^5*g^2*k^2*p*s*y 1 - 2*J^5*g^2*k^2*q*r*y 0 - 4*J^5*g^2*k*o*r*s*y 2 + 2*J^5*g^2*k*p*s^2*y 2 + 2*J^5*g^2*k*q*r^2*y 2 + J^3*g^2*k*o*r*y 1 + J^3*g^2*k*o*s*y 0 - J^3*g^2*k*p*s*y 1 - J^3*g^2*k*q*r*y 0 - 2*J^3*g^2*o*r*s*y 2 + J^3*g^2*p*s^2*y 2 + J^3*g^2*q*r^2*y 2 - J*o^2*y 2 + J*o*r*y 1 + J*o*s*y 0 + J*p*q*y 2 - J*p*s*y 1 - J*q*r*y 0) * hb + (-J^5*b*g*k^2*o*r*y 1 - J^5*b*g*k^2*o*s*y 0 + J^5*b*g*k^2*p*s*y 1 + J^5*b*g*k^2*q*r*y 0 + 2*J^5*b*g*k*o*r*s*y 2 - J^5*b*g*k*p*s^2*y 2 - J^5*b*g*k*q*r^2*y 2 + J^5*g*k^2*o*r*y 1 + J^5*g*k^2*o*s*y 0 - J^5*g*k^2*p*s*y 1 - J^5*g*k^2*q*r*y 0 - 2*J^5*g*k*o*r*s*y 2 + J^5*g*k*p*s^2*y 2 + J^5*g*k*q*r^2*y 2 - J^3*b*g*k*o*r*y 1 - J^3*b*g*k*o*s*y 0 + J^3*b*g*k*p*s*y 1 + J^3*b*g*k*q*r*y 0 + 2*J^3*b*g*o*r*s*y 2 - J^3*b*g*p*s^2*y 2 - J^3*b*g*q*r^2*y 2 + 2*J^3*b*k*o^2*y 2 - J^3*b*k*o*r*y 1 - J^3*b*k*o*s*y 0 - 2*J^3*b*k*p*q*y 2 + J^3*b*k*p*s*y 1 + J^3*b*k*q*r*y 0 - 2*J^3*b*o*r*s*y 2 + J^3*b*p*s^2*y 2 + J^3*b*q*r^2*y 2 + J^3*g*k*o*r*y 1 + J^3*g*k*o*s*y 0 - J^3*g*k*p*s*y 1 - J^3*g*k*q*r*y 0 - 2*J^3*g*o*r*s*y 2 + J^3*g*p*s^2*y 2 + J^3*g*q*r^2*y 2 + J^3*k*o*r*y 1 + J^3*k*o*s*y 0 - J^3*k*p*s*y 1 - J^3*k*q*r*y 0 - 2*J^3*o*r*s*y 2 + J^3*p*s^2*y 2 + J^3*q*r^2*y 2) * hg

theorem t3 (x v w : V3) (hv : v 2 = 0) :
    al (dg b + sy p o r q s k) J * ((cof (dg b) *ᵥ x) ⬝ᵥ ((dg b + sy p o r q s k) *ᵥ crossProduct v w)) =
    al (dg b) J * ((cof (dg b) *ᵥ x) ⬝ᵥ (dg b *ᵥ crossProduct (p1 b g J (sy p o r q s k) v) (p1 b g J (sy p o r q s k) w))) +
      Tht b g J (sy p o r q s k) * (w ⬝ᵥ crossProduct (rh (sy p o r q s k) J *ᵥ x) v) +
      b * g * (jv J ⬝ᵥ w) * (jv J ⬝ᵥ crossProduct x (cof (rh (sy p o r q s k) J) *ᵥ p2 b g J v)) := by
  xq
  simp only [hv]
  linear_combination (-J^8*b^2*g^2*k^4*v 0*w 1*x 2 + J^8*b^2*g^2*k^4*v 1*w 0*x 2 - J^8*b^2*g^2*k^3*r*v 1*w 2*x 2 + J^8*b^2*g^2*k^3*s*v 0*w 2*x 2 - 2*J^6*b^2*g^2*k^3*v 0*w 1*x 2 + 2*J^6*b^2*g^2*k^3*v 1*w 0*x 2 - 2*J^6*b^2*g^2*k^2*r*v 1*w 2*x 2 + 2*J^6*b^2*g^2*k^2*s*v 0*w 2*x 2 + J^6*g^2*k^3*r*v 0*w 1*x 0 - J^6*g^2*k^3*r*v 1*w 0*x 0 + J^6*g^2*k^3*s*v 0*w 1*x 1 - J^6*g^2*k^3*s*v 1*w 0*x 1 + J^6*g^2*k^2*r^2*v 1*w 2*x 0 - J^6*g^2*k^2*r*s*v 0*w 2*x 0 + J^6*g^2*k^2*r*s*v 1*w 2*x 1 - J^6*g^2*k^2*s^2*v 0*w 2*x 1 - J^4*b^2*g^2*k^2*v 0*w 1*x 2 + J^4*b^2*g^2*k^2*v 1*w 0*x 2 - J^4*b^2*g^2*k*r*v 1*w 2*x 2 + J^4*b^2*g^2*k*s*v 0*w 2*x 2 - 2*J^4*b*g*k^2*v 0*w 1*x 2 + J^4*b*g*k^2*v 0*w 2*x 1 + 2*J^4*b*g*k^2*v 1*w 0*x 2 - J^4*b*g*k^2*v 1*w 2*x 0 - J^4*b*g*k*r*v 1*w 2*x 2 + J^4*b*g*k*s*v 0*w 2*x 2 + 2*J^4*g^2*k^2*r*v 0*w 1*x 0 - 2*J^4*g^2*k^2*r*v 1*w 0*x 0 + 2*J^4*g^2*k^2*s*v 0*w 1*x 1 - 2*J^4*g^2*k^2*s*v 1*w 0*x 1 + 2*J^4*g^2*k*r^2*v 1*w 2*x 0 - 2*J^4*g^2*k*r*s*v 0*w 2*x 0 + 2*J^4*g^2*k*r*s*v 1*w 2*x 1 - 2*J^4*g^2*k*s^2*v 0*w 2*x 1 - 2*J^2*b*g*k*v 0*w 1*x 2 + J^2*b*g*k*v 0*w 2*x 1 + 2*J^2*b*g*k*v 1*w 0*x 2 - J^2*b*g*k*v 1*w 2*x 0 - J^2*b*g*r*v 1*w 2*x 2 + J^2*b*g*s*v 0*w 2*x 2 + J^2*g^2*k*r*v 0*w 1*x 0 - J^2*g^2*k*r*v 1*w 0*x 0 + J^2*g^2*k*s*v 0*w 1*x 1 - J^2*g^2*k*s*v 1*w 0*x 1 + J^2*g^2*r^2*v 1*w 2*x 0 - J^2*g^2*r*s*v 0*w 2*x 0 + J^2*g^2*r*s*v 1*w 2*x 1 - J^2*g^2*s^2*v 0*w 2*x 1 - o*v 0*w 2*x 0 + o*v 1*w 2*x 1 + p*v 1*w 2*x 0 - q*v 0*w 2*x 1 + r*v 0*w 1*x 0 - r*v 1*w 0*x 0 + s*v 0*w 1*x 1 - s*v 1*w 0*x 1) * hb + (-J^4*b*g*k^2*r*v 0*w 1*x 0 + J^4*b*g*k^2*r*v 1*w 0*x 0 - J^4*b*g*k^2*s*v 0*w 1*x 1 + J^4*b*g*k^2*s*v 1*w 0*x 1 - J^4*b*g*k*r^2*v 1*w 2*x 0 + J^4*b*g*k*r*s*v 0*w 2*x 0 - J^4*b*g*k*r*s*v 1*w 2*x 1 + J^4*b*g*k*s^2*v 0*w 2*x 1 + J^4*g*k^2*r*v 0*w 1*x 0 - J^4*g*k^2*r*v 1*w 0*x 0 + J^4*g*k^2*s*v 0*w 1*x 1 - J^4*g*k^2*s*v 1*w 0*x 1 + J^4*g*k*r^2*v 1*w 2*x 0 - J^4*g*k*r*s*v 0*w 2*x 0 + J^4*g*k*r*s*v 1*w 2*x 1 - J^4*g*k*s^2*v 0*w 2*x 1 - J^2*b*g*k*r*v 0*w 1*x 0 + J^2*b*g*k*r*v 1*w 0*x 0 - J^2*b*g*k*s*v 0*w 1*x 1 + J^2*b*g*k*s*v 1*w 0*x 1 - J^2*b*g*r^2*v 1*w 2*x 0 + J^2*b*g*r*s*v 0*w 2*x 0 - J^2*b*g*r*s*v 1*w 2*x 1 + J^2*b*g*s^2*v 0*w 2*x 1 + J^2*b*k*o*v 0*w 2*x 0 - J^2*b*k*o*v 1*w 2*x 1 - J^2*b*k*p*v 1*w 2*x 0 + J^2*b*k*q*v 0*w 2*x 1 - J^2*b*k*r*v 0*w 1*x 0 + J^2*b*k*r*v 1*w 0*x 0 - J^2*b*k*s*v 0*w 1*x 1 + J^2*b*k*s*v 1*w 0*x 1 - 2*J^2*b*k*v 0*w 1*x 2 + J^2*b*k*v 0*w 2*x 1 + 2*J^2*b*k*v 1*w 0*x 2 - J^2*b*k*v 1*w 2*x 0 - J^2*b*r*v 1*w 2*x 2 + J^2*b*s*v 0*w 2*x 2 + J^2*g*k*r*v 0*w 1*x 0 - J^2*g*k*r*v 1*w 0*x 0 + J^2*g*k*s*v 0*w 1*x 1 - J^2*g*k*s*v 1*w 0*x 1 + J^2*g*r^2*v 1*w 2*x 0 - J^2*g*r*s*v 0*w 2*x 0 + J^2*g*r*s*v 1*w 2*x 1 - J^2*g*s^2*v 0*w 2*x 1 + J^2*k*r*v 0*w 1*x 0 - J^2*k*r*v 1*w 0*x 0 + J^2*k*s*v 0*w 1*x 1 - J^2*k*s*v 1*w 0*x 1 + J^2*r^2*v 1*w 2*x 0 - J^2*r*s*v 0*w 2*x 0 + J^2*r*s*v 1*w 2*x 1 - J^2*s^2*v 0*w 2*x 1) * hg

theorem t4 (y v w : V3) (hv : v 2 = 0) :
    al (dg b + sy p o r q s k) J * ((cof (sy p o r q s k) *ᵥ y) ⬝ᵥ ((dg b + sy p o r q s k) *ᵥ crossProduct v w)) =
    al (sy p o r q s k) J * ((cof (sy p o r q s k) *ᵥ y) ⬝ᵥ (sy p o r q s k *ᵥ crossProduct (p2 b g J v) (p2 b g J w))) +
      Tht b g J (sy p o r q s k) * (w ⬝ᵥ crossProduct (cof (rh (sy p o r q s k) J) *ᵥ y) v) -
      b * g * (jv J ⬝ᵥ w) * (jv J ⬝ᵥ crossProduct (p1 b g J (sy p o r q s k) v) (cof (rh (sy p o r q s k) J) *ᵥ y)) := by
  xq
  simp only [hv]
  linear_combination (J^6*g^2*k^3*o*r*v 0*w 1*y 1 - J^6*g^2*k^3*o*r*v 1*w 0*y 1 + J^6*g^2*k^3*o*s*v 0*w 1*y 0 - J^6*g^2*k^3*o*s*v 1*w 0*y 0 - J^6*g^2*k^3*p*s*v 0*w 1*y 1 + J^6*g^2*k^3*p*s*v 1*w 0*y 1 - J^6*g^2*k^3*q*r*v 0*w 1*y 0 + J^6*g^2*k^3*q*r*v 1*w 0*y 0 - 2*J^6*g^2*k^2*o*r*s*v 0*w 1*y 2 + 2*J^6*g^2*k^2*o*r*s*v 1*w 0*y 2 + J^6*g^2*k^2*p*s^2*v 0*w 1*y 2 - J^6*g^2*k^2*p*s^2*v 1*w 0*y 2 + J^6*g^2*k^2*q*r^2*v 0*w 1*y 2 - J^6*g^2*k^2*q*r^2*v 1*w 0*y 2 + 2*J^4*g^2*k^2*o*r*v 0*w 1*y 1 - 2*J^4*g^2*k^2*o*r*v 1*w 0*y 1 + 2*J^4*g^2*k^2*o*s*v 0*w 1*y 0 - 2*J^4*g^2*k^2*o*s*v 1*w 0*y 0 - 2*J^4*g^2*k^2*p*s*v 0*w 1*y 1 + 2*J^4*g^2*k^2*p*s*v 1*w 0*y 1 - 2*J^4*g^2*k^2*q*r*v 0*w 1*y 0 + 2*J^4*g^2*k^2*q*r*v 1*w 0*y 0 - 4*J^4*g^2*k*o*r*s*v 0*w 1*y 2 + 4*J^4*g^2*k*o*r*s*v 1*w 0*y 2 + 2*J^4*g^2*k*p*s^2*v 0*w 1*y 2 - 2*J^4*g^2*k*p*s^2*v 1*w 0*y 2 + 2*J^4*g^2*k*q*r^2*v 0*w 1*y 2 - 2*J^4*g^2*k*q*r^2*v 1*w 0*y 2 + J^2*g^2*k*o*r*v 0*w 1*y 1 - J^2*g^2*k*o*r*v 1*w 0*y 1 + J^2*g^2*k*o*s*v 0*w 1*y 0 - J^2*g^2*k*o*s*v 1*w 0*y 0 - J^2*g^2*k*p*s*v 0*w 1*y 1 + J^2*g^2*k*p*s*v 1*w 0*y 1 - J^2*g^2*k*q*r*v 0*w 1*y 0 + J^2*g^2*k*q*r*v 1*w 0*y 0 - 2*J^2*g^2*o*r*s*v 0*w 1*y 2 + 2*J^2*g^2*o*r*s*v 1*w 0*y 2 + J^2*g^2*p*s^2*v 0*w 1*y 2 - J^2*g^2*p*s^2*v 1*w 0*y 2 + J^2*g^2*q*r^2*v 0*w 1*y 2 - J^2*g^2*q*r^2*v 1*w 0*y 2 - o^2*v 0*w 1*y 2 + o^2*v 1*w 0*y 2 + o*r*v 0*w 1*y 1 - o*r*v 1*w 0*y 1 + o*s*v 0*w 1*y 0 - o*s*v 1*w 0*y 0 + p*q*v 0*w 1*y 2 - p*q*v 1*w 0*y 2 - p*s*v 0*w 1*y 1 + p*s*v 1*w 0*y 1 - q*r*v 0*w 1*y 0 + q*r*v 1*w 0*y 0) * hb + (-J^4*b*g*k^2*o*r*v 0*w 1*y 1 + J^4*b*g*k^2*o*r*v 1*w 0*y 1 - J^4*b*g*k^2*o*s*v 0*w 1*y 0 + J^4*b*g*k^2*o*s*v 1*w 0*y 0 + J^4*b*g*k^2*p*s*v 0*w 1*y 1 - J^4*b*g*k^2*p*s*v 1*w 0*y 1 + J^4*b*g*k^2*q*r*v 0*w 1*y 0 - J^4*b*g*k^2*q*r*v 1*w 0*y 0 + 2*J^4*b*g*k*o*r*s*v 0*w 1*y 2 - 2*J^4*b*g*k*o*r*s*v 1*w 0*y 2 - J^4*b*g*k*p*s^2*v 0*w 1*y 2 + J^4*b*g*k*p*s^2*v 1*w 0*y 2 - J^4*b*g*k*q*r^2*v 0*w 1*y 2 + J^4*b*g*k*q*r^2*v 1*w 0*y 2 + J^4*g*k^2*o*r*v 0*w 1*y 1 - J^4*g*k^2*o*r*v 1*w 0*y 1 + J^4*g*k^2*o*s*v 0*w 1*y 0 - J^4*g*k^2*o*s*v 1*w 0*y 0 - J^4*g*k^2*p*s*v 0*w 1*y 1 + J^4*g*k^2*p*s*v 1*w 0*y 1 - J^4*g*k^2*q*r*v 0*w 1*y 0 + J^4*g*k^2*q*r*v 1*w 0*y 0 - 2*J^4*g*k*o*r*s*v 0*w 1*y 2 + 2*J^4*g*k*o*r*s*v 1*w 0*y 2 + J^4*g*k*p*s^2*v 0*w 1*y 2 - J^4*g*k*p*s^2*v 1*w 0*y 2 + J^4*g*k*q*r^2*v 0*w 1*y 2 - J^4*g*k*q*r^2*v 1*w 0*y 2 - J^2*b*g*k*o*r*v 0*w 1*y 1 + J^2*b*g*k*o*r*v 1*w 0*y 1 - J^2*b*g*k*o*s*v 0*w 1*y 0 + J^2*b*g*k*o*s*v 1*w 0*y 0 + J^2*b*g*k*p*s*v 0*w 1*y 1 - J^2*b*g*k*p*s*v 1*w 0*y 1 + J^2*b*g*k*q*r*v 0*w 1*y 0 - J^2*b*g*k*q*r*v 1*w 0*y 0 + 2*J^2*b*g*o*r*s*v 0*w 1*y 2 - 2*J^2*b*g*o*r*s*v 1*w 0*y 2 - J^2*b*g*p*s^2*v 0*w 1*y 2 + J^2*b*g*p*s^2*v 1*w 0*y 2 - J^2*b*g*q*r^2*v 0*w 1*y 2 + J^2*b*g*q*r^2*v 1*w 0*y 2 + 2*J^2*b*k*o^2*v 0*w 1*y 2 - J^2*b*k*o^2*v 0*w 2*y 1 - 2*J^2*b*k*o^2*v 1*w 0*y 2 + J^2*b*k*o^2*v 1*w 2*y 0 - J^2*b*k*o*r*v 0*w 1*y 1 + J^2*b*k*o*r*v 1*w 0*y 1 - J^2*b*k*o*s*v 0*w 1*y 0 + J^2*b*k*o*s*v 1*w 0*y 0 - J^2*b*k*o*v 0*w 2*y 0 + J^2*b*k*o*v 1*w 2*y 1 - 2*J^2*b*k*p*q*v 0*w 1*y 2 + J^2*b*k*p*q*v 0*w 2*y 1 + 2*J^2*b*k*p*q*v 1*w 0*y 2 - J^2*b*k*p*q*v 1*w 2*y 0 + J^2*b*k*p*s*v 0*w 1*y 1 - J^2*b*k*p*s*v 1*w 0*y 1 + J^2*b*k*p*v 0*w 2*y 1 + J^2*b*k*q*r*v 0*w 1*y 0 - J^2*b*k*q*r*v 1*w 0*y 0 - J^2*b*k*q*v 1*w 2*y 0 - 2*J^2*b*o*r*s*v 0*w 1*y 2 + 2*J^2*b*o*r*s*v 0*w 2*y 1 + 2*J^2*b*o*r*s*v 1*w 0*y 2 - 2*J^2*b*o*r*s*v 1*w 2*y 0 + J^2*b*o*r*v 0*w 2*y 2 - J^2*b*o*s*v 1*w 2*y 2 + J^2*b*p*s^2*v 0*w 1*y 2 - J^2*b*p*s^2*v 0*w 2*y 1 - J^2*b*p*s^2*v 1*w 0*y 2 + J^2*b*p*s^2*v 1*w 2*y 0 - J^2*b*p*s*v 0*w 2*y 2 + J^2*b*q*r^2*v 0*w 1*y 2 - J^2*b*q*r^2*v 0*w 2*y 1 - J^2*b*q*r^2*v 1*w 0*y 2 + J^2*b*q*r^2*v 1*w 2*y 0 + J^2*b*q*r*v 1*w 2*y 2 - J^2*b*r^2*v 0*w 2*y 1 + J^2*b*r*s*v 0*w 2*y 0 - J^2*b*r*s*v 1*w 2*y 1 + J^2*b*s^2*v 1*w 2*y 0 + J^2*g*k*o*r*v 0*w 1*y 1 - J^2*g*k*o*r*v 1*w 0*y 1 + J^2*g*k*o*s*v 0*w 1*y 0 - J^2*g*k*o*s*v 1*w 0*y 0 - J^2*g*k*p*s*v 0*w 1*y 1 + J^2*g*k*p*s*v 1*w 0*y 1 - J^2*g*k*q*r*v 0*w 1*y 0 + J^2*g*k*q*r*v 1*w 0*y 0 - 2*J^2*g*o*r*s*v 0*w 1*y 2 + 2*J^2*g*o*r*s*v 1*w 0*y 2 + J^2*g*p*s^2*v 0*w 1*y 2 - J^2*g*p*s^2*v 1*w 0*y 2 + J^2*g*q*r^2*v 0*w 1*y 2 - J^2*g*q*r^2*v 1*w 0*y 2 + J^2*k*o*r*v 0*w 1*y 1 - J^2*k*o*r*v 1*w 0*y 1 + J^2*k*o*s*v 0*w 1*y 0 - J^2*k*o*s*v 1*w 0*y 0 - J^2*k*p*s*v 0*w 1*y 1 + J^2*k*p*s*v 1*w 0*y 1 - J^2*k*q*r*v 0*w 1*y 0 + J^2*k*q*r*v 1*w 0*y 0 - 2*J^2*o*r*s*v 0*w 1*y 2 + 2*J^2*o*r*s*v 1*w 0*y 2 + J^2*p*s^2*v 0*w 1*y 2 - J^2*p*s^2*v 1*w 0*y 2 + J^2*q*r^2*v 0*w 1*y 2 - J^2*q*r^2*v 1*w 0*y 2) * hg

theorem t5 (v u w : V3) (hv : v 2 = 0) (hu : u 2 = 0) :
    al (dg b + sy p o r q s k) J * (dg b + sy p o r q s k).det * det3 v u w =
    al (dg b) J * (dg b).det * det3 (p1 b g J (sy p o r q s k) v) (p1 b g J (sy p o r q s k) u) (p1 b g J (sy p o r q s k) w) +
      al (sy p o r q s k) J * (sy p o r q s k).det * det3 (p2 b g J v) (p2 b g J u) (p2 b g J w) +
      Tht b g J (sy p o r q s k) * ((rh (sy p o r q s k) J *ᵥ crossProduct v u) ⬝ᵥ p1 b g J (sy p o r q s k) w +
        (cof (rh (sy p o r q s k) J) *ᵥ crossProduct v u) ⬝ᵥ p2 b g J w) +
      Tht b g J (sy p o r q s k) * (w ⬝ᵥ (crossProduct (rh (sy p o r q s k) J *ᵥ p1 b g J (sy p o r q s k) v +
          cof (rh (sy p o r q s k) J) *ᵥ p2 b g J v) u -
        crossProduct (rh (sy p o r q s k) J *ᵥ p1 b g J (sy p o r q s k) u + cof (rh (sy p o r q s k) J) *ᵥ p2 b g J u) v)) +
      b * g * (jv J ⬝ᵥ w) * (jv J ⬝ᵥ (crossProduct (p1 b g J (sy p o r q s k) v) (cof (rh (sy p o r q s k) J) *ᵥ p2 b g J u) -
        crossProduct (p1 b g J (sy p o r q s k) u) (cof (rh (sy p o r q s k) J) *ᵥ p2 b g J v))) -
      b * g * Tht b g J (sy p o r q s k) * Lm (sy p o r q s k) J * det3 v u w := by
  xq
  simp only [hv, hu]
  linear_combination (J^8*b^2*g^2*k^4*u 0*v 1*w 2 - J^8*b^2*g^2*k^4*u 1*v 0*w 2 + 2*J^6*b^2*g^2*k^3*u 0*v 1*w 2 - 2*J^6*b^2*g^2*k^3*u 1*v 0*w 2 + 2*J^6*g^2*k^2*o*r*s*u 0*v 1*w 2 - 2*J^6*g^2*k^2*o*r*s*u 1*v 0*w 2 - J^6*g^2*k^2*p*s^2*u 0*v 1*w 2 + J^6*g^2*k^2*p*s^2*u 1*v 0*w 2 - J^6*g^2*k^2*q*r^2*u 0*v 1*w 2 + J^6*g^2*k^2*q*r^2*u 1*v 0*w 2 - J^6*g^2*k^2*r^2*u 0*v 1*w 2 + J^6*g^2*k^2*r^2*u 1*v 0*w 2 - J^6*g^2*k^2*s^2*u 0*v 1*w 2 + J^6*g^2*k^2*s^2*u 1*v 0*w 2 + J^4*b^2*g^2*k^2*u 0*v 1*w 2 - J^4*b^2*g^2*k^2*u 1*v 0*w 2 + 2*J^4*b*g*k^2*u 0*v 1*w 2 - 2*J^4*b*g*k^2*u 1*v 0*w 2 + 4*J^4*g^2*k*o*r*s*u 0*v 1*w 2 - 4*J^4*g^2*k*o*r*s*u 1*v 0*w 2 - 2*J^4*g^2*k*p*s^2*u 0*v 1*w 2 + 2*J^4*g^2*k*p*s^2*u 1*v 0*w 2 - 2*J^4*g^2*k*q*r^2*u 0*v 1*w 2 + 2*J^4*g^2*k*q*r^2*u 1*v 0*w 2 - 2*J^4*g^2*k*r^2*u 0*v 1*w 2 + 2*J^4*g^2*k*r^2*u 1*v 0*w 2 - 2*J^4*g^2*k*s^2*u 0*v 1*w 2 + 2*J^4*g^2*k*s^2*u 1*v 0*w 2 + 2*J^2*b*g*k*u 0*v 1*w 2 - 2*J^2*b*g*k*u 1*v 0*w 2 + 2*J^2*g^2*o*r*s*u 0*v 1*w 2 - 2*J^2*g^2*o*r*s*u 1*v 0*w 2 - J^2*g^2*p*s^2*u 0*v 1*w 2 + J^2*g^2*p*s^2*u 1*v 0*w 2 - J^2*g^2*q*r^2*u 0*v 1*w 2 + J^2*g^2*q*r^2*u 1*v 0*w 2 - J^2*g^2*r^2*u 0*v 1*w 2 + J^2*g^2*r^2*u 1*v 0*w 2 - J^2*g^2*s^2*u 0*v 1*w 2 + J^2*g^2*s^2*u 1*v 0*w 2 + o^2*u 0*v 1*w 2 - o^2*u 1*v 0*w 2 - p*q*u 0*v 1*w 2 + p*q*u 1*v 0*w 2 - p*u 0*v 1*w 2 + p*u 1*v 0*w 2 - q*u 0*v 1*w 2 + q*u 1*v 0*w 2) * hb + (-2*J^4*b*g*k*o*r*s*u 0*v 1*w 2 + 2*J^4*b*g*k*o*r*s*u 1*v 0*w 2 + J^4*b*g*k*p*s^2*u 0*v 1*w 2 - J^4*b*g*k*p*s^2*u 1*v 0*w 2 + J^4*b*g*k*q*r^2*u 0*v 1*w 2 - J^4*b*g*k*q*r^2*u 1*v 0*w 2 + J^4*b*g*k*r^2*u 0*v 1*w 2 - J^4*b*g*k*r^2*u 1*v 0*w 2 + J^4*b*g*k*s^2*u 0*v 1*w 2 - J^4*b*g*k*s^2*u 1*v 0*w 2 + 2*J^4*g*k*o*r*s*u 0*v 1*w 2 - 2*J^4*g*k*o*r*s*u 1*v 0*w 2 - J^4*g*k*p*s^2*u 0*v 1*w 2 + J^4*g*k*p*s^2*u 1*v 0*w 2 - J^4*g*k*q*r^2*u 0*v 1*w 2 + J^4*g*k*q*r^2*u 1*v 0*w 2 - J^4*g*k*r^2*u 0*v 1*w 2 + J^4*g*k*r^2*u 1*v 0*w 2 - J^4*g*k*s^2*u 0*v 1*w 2 + J^4*g*k*s^2*u 1*v 0*w 2 - 2*J^2*b*g*o*r*s*u 0*v 1*w 2 + 2*J^2*b*g*o*r*s*u 1*v 0*w 2 + J^2*b*g*p*s^2*u 0*v 1*w 2 - J^2*b*g*p*s^2*u 1*v 0*w 2 + J^2*b*g*q*r^2*u 0*v 1*w 2 - J^2*b*g*q*r^2*u 1*v 0*w 2 + J^2*b*g*r^2*u 0*v 1*w 2 - J^2*b*g*r^2*u 1*v 0*w 2 + J^2*b*g*s^2*u 0*v 1*w 2 - J^2*b*g*s^2*u 1*v 0*w 2 - 2*J^2*b*k*o^2*u 0*v 1*w 2 + 2*J^2*b*k*o^2*u 1*v 0*w 2 + 2*J^2*b*k*p*q*u 0*v 1*w 2 - 2*J^2*b*k*p*q*u 1*v 0*w 2 + 2*J^2*b*k*p*u 0*v 1*w 2 - 2*J^2*b*k*p*u 1*v 0*w 2 + 2*J^2*b*k*q*u 0*v 1*w 2 - 2*J^2*b*k*q*u 1*v 0*w 2 + 2*J^2*b*k*u 0*v 1*w 2 - 2*J^2*b*k*u 1*v 0*w 2 + 2*J^2*b*o*r*s*u 0*v 1*w 2 - 2*J^2*b*o*r*s*u 1*v 0*w 2 - J^2*b*p*s^2*u 0*v 1*w 2 + J^2*b*p*s^2*u 1*v 0*w 2 - J^2*b*q*r^2*u 0*v 1*w 2 + J^2*b*q*r^2*u 1*v 0*w 2 - J^2*b*r^2*u 0*v 1*w 2 + J^2*b*r^2*u 1*v 0*w 2 - J^2*b*s^2*u 0*v 1*w 2 + J^2*b*s^2*u 1*v 0*w 2 + 2*J^2*g*o*r*s*u 0*v 1*w 2 - 2*J^2*g*o*r*s*u 1*v 0*w 2 - J^2*g*p*s^2*u 0*v 1*w 2 + J^2*g*p*s^2*u 1*v 0*w 2 - J^2*g*q*r^2*u 0*v 1*w 2 + J^2*g*q*r^2*u 1*v 0*w 2 - J^2*g*r^2*u 0*v 1*w 2 + J^2*g*r^2*u 1*v 0*w 2 - J^2*g*s^2*u 0*v 1*w 2 + J^2*g*s^2*u 1*v 0*w 2 + 2*J^2*o*r*s*u 0*v 1*w 2 - 2*J^2*o*r*s*u 1*v 0*w 2 - J^2*p*s^2*u 0*v 1*w 2 + J^2*p*s^2*u 1*v 0*w 2 - J^2*q*r^2*u 0*v 1*w 2 + J^2*q*r^2*u 1*v 0*w 2 - J^2*r^2*u 0*v 1*w 2 + J^2*r^2*u 1*v 0*w 2 - J^2*s^2*u 0*v 1*w 2 + J^2*s^2*u 1*v 0*w 2) * hg

theorem tS (z t : V3) : z ⬝ᵥ (cof (rh (dg b + sy p o r q s k) J) *ᵥ t) =
    p1 b g J (sy p o r q s k) z ⬝ᵥ p1 b g J (sy p o r q s k) t + p2 b g J z ⬝ᵥ (cof (rh (sy p o r q s k) J) *ᵥ p2 b g J t) +
      (Tht b g J (sy p o r q s k) * (z ⬝ᵥ (S2of (rh (sy p o r q s k) J) *ᵥ t)) +
        (b * g) ^ 2 * Lm (sy p o r q s k) J * (jv J ⬝ᵥ z) * (jv J ⬝ᵥ t)) := by
  xq
  linear_combination (J^6*g^2*k^2*r^2*t 1*z 1 - J^6*g^2*k^2*r*s*t 0*z 1 - J^6*g^2*k^2*r*s*t 1*z 0 + J^6*g^2*k^2*s^2*t 0*z 0 + 2*J^4*g^2*k*r^2*t 1*z 1 - 2*J^4*g^2*k*r*s*t 0*z 1 - 2*J^4*g^2*k*r*s*t 1*z 0 + 2*J^4*g^2*k*s^2*t 0*z 0 + J^2*g^2*r^2*t 1*z 1 - J^2*g^2*r*s*t 0*z 1 - J^2*g^2*r*s*t 1*z 0 + J^2*g^2*s^2*t 0*z 0 - o*t 0*z 1 - o*t 1*z 0 + p*t 1*z 1 + q*t 0*z 0 + t 0*z 0 + t 1*z 1) * hb + (-J^4*b*g*k*r^2*t 1*z 1 + J^4*b*g*k*r*s*t 0*z 1 + J^4*b*g*k*r*s*t 1*z 0 - J^4*b*g*k*s^2*t 0*z 0 + J^4*g*k*r^2*t 1*z 1 - J^4*g*k*r*s*t 0*z 1 - J^4*g*k*r*s*t 1*z 0 + J^4*g*k*s^2*t 0*z 0 - J^2*b*g*r^2*t 1*z 1 + J^2*b*g*r*s*t 0*z 1 + J^2*b*g*r*s*t 1*z 0 - J^2*b*g*s^2*t 0*z 0 + 2*J^2*b*k*o*t 0*z 1 + 2*J^2*b*k*o*t 1*z 0 - 2*J^2*b*k*p*t 1*z 1 - 2*J^2*b*k*q*t 0*z 0 - 2*J^2*b*k*t 0*z 0 - 2*J^2*b*k*t 1*z 1 - J^2*b*o*r*t 1*z 2 - J^2*b*o*r*t 2*z 1 - J^2*b*o*s*t 0*z 2 - J^2*b*o*s*t 2*z 0 + J^2*b*p*s*t 1*z 2 + J^2*b*p*s*t 2*z 1 + J^2*b*q*r*t 0*z 2 + J^2*b*q*r*t 2*z 0 + J^2*b*r^2*t 1*z 1 - J^2*b*r*s*t 0*z 1 - J^2*b*r*s*t 1*z 0 + J^2*b*r*t 0*z 2 + J^2*b*r*t 2*z 0 + J^2*b*s^2*t 0*z 0 + J^2*b*s*t 1*z 2 + J^2*b*s*t 2*z 1 + J^2*g*r^2*t 1*z 1 - J^2*g*r*s*t 0*z 1 - J^2*g*r*s*t 1*z 0 + J^2*g*s^2*t 0*z 0 + J^2*r^2*t 1*z 1 - J^2*r*s*t 0*z 1 - J^2*r*s*t 1*z 0 + J^2*s^2*t 0*z 0) * hg

theorem k1 (z : V3) : kv (dg b) J (p1 b g J (sy p o r q s k) z) = kv (dg b + sy p o r q s k) J z := by
  symm; apply vext
  · xq
    linear_combination (-J^4*g*k^2*z 0 + J^4*g*k*r*z 2 - J^2*g*k*z 0 + J^2*g*r*z 2) * hb + (-J^2*k*z 0 + J^2*r*z 2) * hg
  · xq
    linear_combination (-J^4*g*k^2*z 1 + J^4*g*k*s*z 2 - J^2*g*k*z 1 + J^2*g*s*z 2) * hb + (-J^2*k*z 1 + J^2*s*z 2) * hg
  · xq
    ring

theorem k2 (z : V3) : kv (sy p o r q s k) J (p2 b g J z) = kv (dg b + sy p o r q s k) J z := by
  symm; apply vext
  · xq
    linear_combination (0) * hb + (-J^2*b*z 0) * hg
  · xq
    linear_combination (0) * hb + (-J^2*b*z 1) * hg
  · xq
    ring

theorem tht_eq : Tht b g J (sy p o r q s k) = b * g * al (dg b + sy p o r q s k) J := by
  xq
  linear_combination (-J^4*g^2*k^2 - J^2*g^2*k - g) * hb + (J^2*b*g*k - J^2*g*k - 1) * hg

end types

theorem jv_dot (J : ℝ) (v : V3) : jv J ⬝ᵥ v = J * v 2 := by
  simp only [jv, dotProduct, Fin.sum_univ_three, Matrix.cons_val]; ring

theorem p1_orth (b g J : ℝ) (B : M3) {v : V3} (hv : v 2 = 0) : p1 b g J B v = (1 + b * g * jrj B J) • v := by
  rw [p1, jv_dot, hv]; simp

theorem p2_orth (b g J : ℝ) {v : V3} (hv : v 2 = 0) : p2 b g J v = (1 + b * g * (jv J ⬝ᵥ jv J)) • v := by
  rw [p2, jv_dot J v, hv]; simp

theorem cross_ss (c : ℝ) (v u j : V3) (nu : ℝ) (h : crossProduct v u = nu • j) :
    crossProduct (c • v) (c • u) = (c ^ 2 * nu) • j := by
  simp only [map_smul, LinearMap.smul_apply, h, smul_smul]; congr 1; ring

theorem jp1 (b g J : ℝ) (B : M3) (w : V3) : jv J ⬝ᵥ p1 b g J B w = jv J ⬝ᵥ w := by
  rw [p1, dotProduct_sub, dotProduct_smul, dotProduct_smul, ← jrj, smul_eq_mul, smul_eq_mul]; ring

theorem jp2 (b g J : ℝ) (w : V3) : jv J ⬝ᵥ p2 b g J w = jv J ⬝ᵥ w := by
  rw [p2, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring

theorem Lam_eq (R : M3) (J : ℝ) : jv J ⬝ᵥ ((R * S2of R) *ᵥ jv J) = J ^ 2 * (cof R 0 0 + cof R 1 1) := by
  xq; ring

theorem al_eq (b p o r q s k J : ℝ) : al (dg b + sy p o r q s k) J = 1 + J ^ 2 * (b + k) := by
  xq; ring

/-- The sum of the parts of (M2), with every matrix opaque. -/
theorem comb {α α₁ α₂ δ δ₁ δ₂ Th L ga nu θ₁ θ₂ : ℝ} {B B₁ B₂ R C : M3}
    {j v u w x₁ x₂ x₃ y₁ y₂ y₃ d₁ d₂ d₃ c₁ c₂ c₃ v' u' w' v'' u'' w'' : V3}
    (h1 : α * (d₃ ⬝ᵥ (B *ᵥ j)) = α₁ * θ₁ * (d₃ ⬝ᵥ (B₁ *ᵥ j)) + Th * ((R *ᵥ j) ⬝ᵥ x₃))
    (h2 : α * (c₃ ⬝ᵥ (B *ᵥ j)) = α₂ * θ₂ * (c₃ ⬝ᵥ (B₂ *ᵥ j)) + Th * ((C *ᵥ j) ⬝ᵥ y₃))
    (h01 : j ⬝ᵥ crossProduct d₁ c₂ = ga * (j ⬝ᵥ crossProduct x₁ (C *ᵥ y₂)))
    (h02 : j ⬝ᵥ crossProduct d₂ c₁ = ga * (j ⬝ᵥ crossProduct x₂ (C *ᵥ y₁)))
    (h31 : α * (d₁ ⬝ᵥ (B *ᵥ crossProduct u w)) = α₁ * (d₁ ⬝ᵥ (B₁ *ᵥ crossProduct u' w')) +
      Th * (w ⬝ᵥ crossProduct (R *ᵥ x₁) u) + ga * (j ⬝ᵥ w) * (j ⬝ᵥ crossProduct x₁ (C *ᵥ u'')))
    (h32 : α * (d₂ ⬝ᵥ (B *ᵥ crossProduct v w)) = α₁ * (d₂ ⬝ᵥ (B₁ *ᵥ crossProduct v' w')) +
      Th * (w ⬝ᵥ crossProduct (R *ᵥ x₂) v) + ga * (j ⬝ᵥ w) * (j ⬝ᵥ crossProduct x₂ (C *ᵥ v'')))
    (h41 : α * (c₁ ⬝ᵥ (B *ᵥ crossProduct u w)) = α₂ * (c₁ ⬝ᵥ (B₂ *ᵥ crossProduct u'' w'')) +
      Th * (w ⬝ᵥ crossProduct (C *ᵥ y₁) u) - ga * (j ⬝ᵥ w) * (j ⬝ᵥ crossProduct u' (C *ᵥ y₁)))
    (h42 : α * (c₂ ⬝ᵥ (B *ᵥ crossProduct v w)) = α₂ * (c₂ ⬝ᵥ (B₂ *ᵥ crossProduct v'' w'')) +
      Th * (w ⬝ᵥ crossProduct (C *ᵥ y₂) v) - ga * (j ⬝ᵥ w) * (j ⬝ᵥ crossProduct v' (C *ᵥ y₂)))
    (h5 : α * δ * (nu * (j ⬝ᵥ w)) = α₁ * δ₁ * det3 v' u' w' + α₂ * δ₂ * det3 v'' u'' w'' +
      Th * (nu * ((R *ᵥ j) ⬝ᵥ w') + nu * ((C *ᵥ j) ⬝ᵥ w'')) +
      Th * (w ⬝ᵥ (crossProduct (R *ᵥ v' + C *ᵥ v'') u - crossProduct (R *ᵥ u' + C *ᵥ u'') v)) +
      ga * (j ⬝ᵥ w) * (j ⬝ᵥ (crossProduct v' (C *ᵥ u'') - crossProduct u' (C *ᵥ v''))) - ga * Th * L * (nu * (j ⬝ᵥ w))) :
    α * δ * (nu * (j ⬝ᵥ w)) + (crossProduct (d₁ + c₁) (d₂ + c₂) ⬝ᵥ j) * (j ⬝ᵥ w) +
      α * ((d₁ + c₁) ⬝ᵥ (B *ᵥ crossProduct u w) + (d₂ + c₂) ⬝ᵥ (B *ᵥ crossProduct w v) + nu * ((d₃ + c₃) ⬝ᵥ (B *ᵥ j))) =
    α₁ * δ₁ * det3 v' u' w' + (crossProduct d₁ d₂ ⬝ᵥ j) * (j ⬝ᵥ w) +
      α₁ * (d₁ ⬝ᵥ (B₁ *ᵥ crossProduct u' w') + d₂ ⬝ᵥ (B₁ *ᵥ crossProduct w' v') + θ₁ * nu * (d₃ ⬝ᵥ (B₁ *ᵥ j))) +
    (α₂ * δ₂ * det3 v'' u'' w'' + (crossProduct c₁ c₂ ⬝ᵥ j) * (j ⬝ᵥ w) +
      α₂ * (c₁ ⬝ᵥ (B₂ *ᵥ crossProduct u'' w'') + c₂ ⬝ᵥ (B₂ *ᵥ crossProduct w'' v'') + θ₂ * nu * (c₃ ⬝ᵥ (B₂ *ᵥ j)))) +
    Th * nu * ((R *ᵥ j) ⬝ᵥ (x₃ + w') + (C *ᵥ j) ⬝ᵥ (y₃ + w'')) +
    Th * (w ⬝ᵥ (crossProduct (R *ᵥ (x₁ + v') + C *ᵥ (y₁ + v'')) u - crossProduct (R *ᵥ (x₂ + u') + C *ᵥ (y₂ + u'')) v)) +
    ga * (w ⬝ᵥ j) * (j ⬝ᵥ (crossProduct (x₁ + v') (C *ᵥ (y₂ + u'')) - crossProduct (x₂ + u') (C *ᵥ (y₁ + v''))) - Th * L * nu) := by
  have a1 : crossProduct w v = -crossProduct v w := (cross_anticomm v w).symm
  have a2 : crossProduct w' v' = -crossProduct v' w' := (cross_anticomm v' w').symm
  have a3 : crossProduct w'' v'' = -crossProduct v'' w'' := (cross_anticomm v'' w'').symm
  have a4 : crossProduct c₁ d₂ = -crossProduct d₂ c₁ := (cross_anticomm d₂ c₁).symm
  have a5 : w ⬝ᵥ j = j ⬝ᵥ w := dotProduct_comm _ _
  have a6 : crossProduct u' (C *ᵥ y₁) ⬝ᵥ j = j ⬝ᵥ crossProduct u' (C *ᵥ y₁) := dotProduct_comm _ _
  rw [a5, dotProduct_comm (crossProduct (d₁ + c₁) (d₂ + c₂)), dotProduct_comm (crossProduct d₁ d₂), dotProduct_comm (crossProduct c₁ c₂), a1, a2, a3]
  simp only [map_add, LinearMap.add_apply, Matrix.mulVec_add, dotProduct_add, add_dotProduct, dotProduct_sub, a4, dotProduct_neg,
    Matrix.mulVec_neg] at h5 ⊢
  linear_combination h5 + (j ⬝ᵥ w) * h01 - (j ⬝ᵥ w) * h02 + nu * h1 + nu * h2 + h31 - h32 + h41 - h42

theorem sy_of {M : M3} (h : M.transpose = M) : M = sy (M 0 0) (M 0 1) (M 0 2) (M 1 1) (M 1 2) (M 2 2) := by
  have e : ∀ i k, M i k = M k i := fun i k => congrFun (congrFun h k) i
  apply mext <;> simp only [sy, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val', Matrix.cons_val_fin_one]
  exacts [e 1 0, e 2 0, e 2 1]

theorem symm_of_posDef {M : M3} (h : M.PosDef) : M.transpose = M := by
  have := h.isHermitian; rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this

theorem dg_of {M : M3} (h : M.PosDef) {J : ℝ} (h1 : rh M J = 1) :
    M = dg (M 2 2) ∧ M 2 2 + M 2 2 ^ 2 * J ^ 2 = 1 := by
  have hs := symm_of_posDef h
  have hk : 0 < M 2 2 := h.diag_pos
  have e : ∀ i k, M i k = M k i := fun i k => congrFun (congrFun hs k) i
  have f : ∀ i k, M i k + (M i 2 * J) * (M k 2 * J) = (1 : M3) i k := fun i k => by
    rw [← h1]; simp only [rh, jv, Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val]
    ring
  have f00 := f 0 0; have f01 := f 0 1; have f02 := f 0 2; have f11 := f 1 1; have f12 := f 1 2; have f22 := f 2 2
  simp only [Matrix.one_fin_three, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val', Matrix.cons_val_fin_one] at f00 f01 f02 f11 f12 f22
  have hp : (1 + M 2 2 * J ^ 2) ≠ 0 := by positivity
  have z02 : M 0 2 = 0 := (mul_eq_zero.1 (show M 0 2 * (1 + M 2 2 * J ^ 2) = 0 by linear_combination f02)).resolve_right hp
  have z12 : M 1 2 = 0 := (mul_eq_zero.1 (show M 1 2 * (1 + M 2 2 * J ^ 2) = 0 by linear_combination f12)).resolve_right hp
  rw [z02] at f00 f01; rw [z12] at f01 f11
  refine ⟨?_, by linear_combination f22⟩
  apply mext <;> simp only [dg, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val', Matrix.cons_val_fin_one]
  · linear_combination f00
  · linear_combination f01
  · exact z02
  · rw [e]; linear_combination f01
  · linear_combination f11
  · exact z12
  · rw [e]; exact z02
  · rw [e]; exact z12

theorem Dt_eq (d : Dat) (hB : d.B.transpose = d.B) (hd : d.B.det ≠ 0) (e : V3) :
    d.D.transpose *ᵥ e = cof d.B *ᵥ (d.gX.transpose *ᵥ e) := by
  rw [Dat.gX, Matrix.transpose_smul, Matrix.transpose_mul, hB, Matrix.mulVec_mulVec, Matrix.mul_smul, ← Matrix.mul_assoc,
    cof_mulB d hB, Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hd, one_smul]

/-- Everything in the frame. -/
theorem frame {d₁ d₂ : Dat} {j : V3} {J : ℝ} (h : Frm d₁ d₂ j J) :
    ∃ b g p o r q s k : ℝ, d₁.B = dg b ∧ d₂.B = sy p o r q s k ∧ b + b ^ 2 * J ^ 2 = 1 ∧ g * (1 + J ^ 2 * k) = 1 ∧
      0 < b ∧ 0 < g ∧ 0 < k ∧ mga d₁ d₂ (jv J) = b * g := by
  obtain ⟨-, hj, h1, h2, h3⟩ := h
  have hj' : j = jv J := hj
  subst hj'
  obtain ⟨e1, e2⟩ := dg_of h1 (J := J) h3
  have hk : 0 < d₂.B 2 2 := h2.diag_pos
  have hb : 0 < d₁.B 2 2 := h1.diag_pos
  have hp : 0 < 1 + J ^ 2 * d₂.B 2 2 := by positivity
  refine ⟨d₁.B 2 2, (1 + J ^ 2 * d₂.B 2 2)⁻¹, _, _, _, _, _, _, e1, sy_of (symm_of_posDef h2), e2, inv_mul_cancel₀ hp.ne', hb, inv_pos.2 hp, hk, ?_⟩
  have g1 : ∀ d : Dat, d.gal (jv J) = 1 + J ^ 2 * d.B 2 2 := fun d => by
    simp only [Dat.gal, jv, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val]; ring
  rw [mga, g1, g1, mul_inv]
  congr 1
  refine inv_eq_of_mul_eq_one_right ?_
  linear_combination e2

/-- The quantities of step 7 in the frame. -/
structure Fr (d₁ d₂ : Dat) (J b g p o r q s k : ℝ) : Prop where
  e1 : d₁.B = dg b
  e2 : d₂.B = sy p o r q s k
  s1 : d₁.B.transpose = d₁.B
  s2 : d₂.B.transpose = d₂.B
  s3 : (d₁.add d₂).B.transpose = (d₁.add d₂).B
  n1 : d₁.B.det ≠ 0
  n2 : d₂.B.det ≠ 0
  n3 : (d₁.add d₂).B.det ≠ 0
  hb : b + b ^ 2 * J ^ 2 = 1
  hg : g * (1 + J ^ 2 * k) = 1
  b0 : 0 < b
  g0 : 0 < g
  k0 : 0 < k
  eB : (d₁.add d₂).B = dg b + sy p o r q s k
  hga : mga d₁ d₂ (jv J) = b * g
  hrho : mrho d₂ (jv J) = rh (sy p o r q s k) J
  hC : mC d₂ (jv J) = cof (rh (sy p o r q s k) J)
  hTh : mTh d₁ d₂ (jv J) = Tht b g J (sy p o r q s k)
  hL : mLam d₂ (jv J) = Lm (sy p o r q s k) J
  q1 : ∀ v, mpi₁ d₁ d₂ (jv J) v = p1 b g J (sy p o r q s k) v
  q2 : ∀ v, mpi₂ d₁ d₂ (jv J) v = p2 b g J v
  hS1 : d₁.gS (jv J) = 1
  hka1 : d₁.gka (jv J) = 1
  hS2 : d₂.gS (jv J) = cof (rh (sy p o r q s k) J)
  hS : (d₁.add d₂).gS (jv J) = cof (rh (dg b + sy p o r q s k) J)
  K1 : ∀ v, Kd d₁ (jv J) *ᵥ v = kv (dg b) J v
  K2 : ∀ v, Kd d₂ (jv J) *ᵥ v = kv (sy p o r q s k) J v
  K3 : ∀ v, Kd (d₁.add d₂) (jv J) *ᵥ v = kv (dg b + sy p o r q s k) J v
  a1 : d₁.gal (jv J) = al (dg b) J
  a2 : d₂.gal (jv J) = al (sy p o r q s k) J
  a3 : (d₁.add d₂).gal (jv J) = al (dg b + sy p o r q s k) J

theorem bundle {d₁ d₂ : Dat} {J : ℝ} (h : Frm d₁ d₂ (jv J) J) : ∃ b g p o r q s k : ℝ, Fr d₁ d₂ J b g p o r q s k := by
  obtain ⟨b, g, p, o, r, q, s, k, e1, e2, hb, hg, b0, g0, k0, hga⟩ := frame h
  have hs : (d₁.add d₂).B.PosDef := h.2.2.1.add h.2.2.2.1
  have eB : (d₁.add d₂).B = dg b + sy p o r q s k := by rw [← e1, ← e2]; rfl
  have hrho : mrho d₂ (jv J) = rh (sy p o r q s k) J := by rw [← e2]; rfl
  have hC : mC d₂ (jv J) = cof (rh (sy p o r q s k) J) := by rw [mC, hrho]
  refine ⟨b, g, p, o, r, q, s, k, e1, e2, symm_of_posDef h.2.2.1, symm_of_posDef h.2.2.2.1, symm_of_posDef hs,
    h.2.2.1.det_pos.ne', h.2.2.2.1.det_pos.ne', hs.det_pos.ne', hb, hg, b0, g0, k0, eB, hga, hrho, hC,
    ?_, ?_, ?_, ?_, ?_, ?_, hC, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mTh, hga, hrho]; rfl
  · rw [mLam, hrho]; rfl
  · intro v; rw [mpi₁, hga, hrho]; rfl
  · intro v; rw [mpi₂, hga]; rfl
  · rw [Dat.gS, h.2.2.2.2]; simp [cof]
  · rw [Dat.gka, h.2.2.2.2, Matrix.det_one]
  · rw [← eB]; rfl
  · intro v; rw [Kd_mulVec, ← e1]; rfl
  · intro v; rw [Kd_mulVec, ← e2]; rfl
  · intro v; rw [Kd_mulVec, ← eB]; rfl
  · rw [← e1]; rfl
  · rw [← e2]; rfl
  · rw [← eB]; rfl

end IdentityAux

open IdentityAux

theorem m1_pf : m1_st := by
  intro d₁ d₂ j J h
  have hj : j = jv J := h.2.1
  subst hj
  obtain ⟨b, g, p, o, r, q, s, k, F⟩ := bundle h
  have hJ : 0 < J := h.1
  refine ⟨?_, gDl_posDef h.2.2.2.1 _, ?_, ?_⟩
  · have := F.b0; have := F.g0; have := F.k0
    rw [F.hTh, tht_eq F.hb F.hg, al_eq]; positivity
  · have hc : (mC d₂ (jv J)).PosDef := cof_posDef (gDl_posDef h.2.2.2.1 (jv J))
    have h0 := hc.diag_pos (i := 0)
    have h1 := hc.diag_pos (i := 1)
    rw [F.hC] at h0 h1
    rw [F.hL, Lm, Lam_eq]
    exact mul_pos (by positivity) (add_pos h0 h1)
  · intro e v e' v'
    have H := qf_data (d₁.add d₂) (jv J) F.s3 F.n3 e v e' v'
    have H1 := qf_data d₁ (jv J) F.s1 F.n1 e (p1 b g J (sy p o r q s k) v) e' (p1 b g J (sy p o r q s k) v')
    have H2 := qf_data d₂ (jv J) F.s2 F.n2 e (p2 b g J v) e' (p2 b g J v')
    have T := tS F.hb F.hg (p := p) (o := o) (r := r) (q := q) (s := s) v v'
    have eA : (d₁.add d₂).A = d₁.A + d₂.A := rfl
    have eD : (d₁.add d₂).D = d₁.D + d₂.D := rfl
    simp only [F.K3, eA, eD, Matrix.add_mulVec, dotProduct_add, F.hS] at H
    simp only [F.K1, k1 F.hb F.hg, F.hS1, Matrix.one_mulVec] at H1
    simp only [F.K2, k2 F.hb F.hg, F.hS2] at H2
    simp only [mc, mg₁, mg₂, F.q1, F.q2, F.hTh, F.hL, F.hrho, F.hga, F.hC, F.hS]
    linear_combination H - H1 - H2 + T

set_option maxHeartbeats 1000000 in
theorem m2_pf : m2_st := by
  intro d₁ d₂ j J h e₁ e₂ e₃ v₁ v₂ w nu hv₁ hv₂ hn
  have hj : j = jv J := h.2.1
  subst hj
  obtain ⟨b, g, p, o, r, q, s, k, F⟩ := bundle h
  have hJ : 0 < J := h.1
  rw [dotProduct_comm] at hv₁ hv₂
  have hz1 : v₁ 2 = 0 := by rw [jv_dot] at hv₁; exact (mul_eq_zero.1 hv₁).resolve_left hJ.ne'
  have hz2 : v₂ 2 = 0 := by rw [jv_dot] at hv₂; exact (mul_eq_zero.1 hv₂).resolve_left hJ.ne'
  have hc1 : crossProduct (p1 b g J (sy p o r q s k) v₁) (p1 b g J (sy p o r q s k) v₂) =
      ((1 + b * g * jrj (sy p o r q s k) J) ^ 2 * nu) • jv J := by
    rw [p1_orth _ _ _ _ hz1, p1_orth _ _ _ _ hz2]; exact cross_ss _ _ _ _ _ hn
  have hc2 : crossProduct (p2 b g J v₁) (p2 b g J v₂) = ((1 + b * g * (jv J ⬝ᵥ jv J)) ^ 2 * nu) • jv J := by
    rw [p2_orth _ _ _ hz1, p2_orth _ _ _ hz2]; exact cross_ss _ _ _ _ _ hn
  have hdet : det3 v₁ v₂ w = nu * (jv J ⬝ᵥ w) := by rw [det3, hn, smul_dotProduct, smul_eq_mul]
  have eDt : ∀ e, (d₁.add d₂).D.transpose *ᵥ e = d₁.D.transpose *ᵥ e + d₂.D.transpose *ᵥ e := fun e => by
    rw [← Matrix.add_mulVec, ← Matrix.transpose_add]; rfl
  have eY : (d₁.add d₂).Y = d₁.Y + d₂.Y := rfl
  have ea : (d₁.add d₂).a = d₁.a + d₂.a := rfl
  have H := phf_data (d₁.add d₂) (jv J) F.s3 F.n3 e₁ e₂ e₃ v₁ v₂ w
  have H1 := phf_data d₁ (jv J) F.s1 F.n1 e₁ e₂ e₃ (p1 b g J (sy p o r q s k) v₁) (p1 b g J (sy p o r q s k) v₂)
    (p1 b g J (sy p o r q s k) w)
  have H2 := phf_data d₂ (jv J) F.s2 F.n2 e₁ e₂ e₃ (p2 b g J v₁) (p2 b g J v₂) (p2 b g J w)
  have T5 := t5 F.hb F.hg (p := p) (o := o) (r := r) (q := q) (s := s) v₁ v₂ w hz1 hz2
  simp only [hn, hdet, Matrix.mulVec_smul, smul_dotProduct, smul_eq_mul] at T5
  have R := comb
    (t1 F.hb F.hg (p := p) (o := o) (r := r) (q := q) (s := s) (d₁.gX.transpose *ᵥ e₃)) (t2 F.hb F.hg (p := p) (o := o) (r := r) (q := q) (s := s) (d₂.gX.transpose *ᵥ e₃))
    (t0 F.hb F.hg (p := p) (o := o) (r := r) (q := q) (s := s) (d₁.gX.transpose *ᵥ e₁) (d₂.gX.transpose *ᵥ e₂)) (t0 F.hb F.hg (p := p) (o := o) (r := r) (q := q) (s := s) (d₁.gX.transpose *ᵥ e₂) (d₂.gX.transpose *ᵥ e₁))
    (t3 F.hb F.hg (p := p) (o := o) (r := r) (q := q) (s := s) (d₁.gX.transpose *ᵥ e₁) v₂ w hz2) (t3 F.hb F.hg (p := p) (o := o) (r := r) (q := q) (s := s) (d₁.gX.transpose *ᵥ e₂) v₁ w hz1)
    (t4 F.hb F.hg (p := p) (o := o) (r := r) (q := q) (s := s) (d₂.gX.transpose *ᵥ e₁) v₂ w hz2) (t4 F.hb F.hg (p := p) (o := o) (r := r) (q := q) (s := s) (d₂.gX.transpose *ᵥ e₂) v₁ w hz1) T5
  simp only [F.K3, F.a3, ea, eY, eDt, Dt_eq d₁ F.s1 F.n1, Dt_eq d₂ F.s2 F.n2, F.e1, F.e2, F.eB, hn, hdet, hv₁, hv₂,
    Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, Matrix.add_mulVec (d₁.Y), dotProduct_add] at H
  simp only [F.K1, k1 F.hb F.hg, F.a1, F.hS1, F.hka1, Dt_eq d₁ F.s1 F.n1, F.e1, hc1, jp1, hv₁, hv₂,
    Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul] at H1
  simp only [F.K2, k2 F.hb F.hg, F.a2, Dt_eq d₂ F.s2 F.n2, F.e2, hc2, jp2, hv₁, hv₂,
    Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul] at H2
  have hC' : cof (rh (sy p o r q s k) J) = d₂.gS (jv J) := F.hS2.symm
  simp only [mc, mg₁, mg₂, F.q1, F.q2, F.hTh, F.hL, F.hrho, F.hga, F.hC]
  rw [hC'] at R ⊢
  linear_combination H - H1 - H2 + R

namespace IdentityAux

theorem cof_mul_tr (P : M3) : cof P * P.transpose = P.det • 1 := by
  rw [cof, ← Matrix.transpose_mul, Matrix.mul_adjugate, Matrix.transpose_smul, Matrix.transpose_one]

theorem mul_cof_tr (P : M3) : P * (cof P).transpose = P.det • 1 := by
  rw [cof, Matrix.transpose_transpose, Matrix.mul_adjugate]

theorem cof_tr (P : M3) : cof P.transpose = (cof P).transpose := by
  simp only [cof, Matrix.adjugate_transpose]

/-- Congruence cancels. -/
theorem cancel {c : ℝ} (hc : c ≠ 0) {P M M' : M3} (h : P * M' * P.transpose = c ^ 2 • M) (X Y : M3) :
    (c⁻¹ • (X * P)) * M' * (c⁻¹ • (Y * P)).transpose = X * M * Y.transpose := by
  have e : X * P * M' * (P.transpose * Y.transpose) = X * (P * M' * P.transpose) * Y.transpose := by
    simp only [Matrix.mul_assoc]
  rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, e, h, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, smul_smul, show c⁻¹ * c⁻¹ * c ^ 2 = 1 by field_simp, one_smul]

theorem ip_gen (X S r : M3) : ip (X * S) r = (r * S.transpose * X.transpose).trace := by
  rw [ip, Matrix.transpose_mul, Matrix.trace_mul_comm, Matrix.mul_assoc]

theorem det_sc {c : ℝ} (hc : c ≠ 0) {P X : M3} (h : P.det = c) : (c⁻¹ • (X * P)).det = (c ^ 2)⁻¹ * X.det := by
  rw [Matrix.det_smul, Matrix.det_mul, h, Fintype.card_fin]; field_simp

end IdentityAux

open IdentityAux

theorem cov_pf : cov_st := by
  intro d j P hP hB
  obtain ⟨c, hc⟩ : ∃ c, c = P.det := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := hc ▸ hP.ne'
  have hu : IsUnit P.det := hP.ne'.isUnit
  have hb : (d.fr P).B *ᵥ (P⁻¹ *ᵥ j) = P.transpose *ᵥ (d.B *ᵥ j) := by
    show (P.transpose * d.B * P) *ᵥ (P⁻¹ *ᵥ j) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv P hu, Matrix.mul_one, Matrix.mulVec_mulVec]
  have hDl : (d.fr P).gDl (P⁻¹ *ᵥ j) = P.transpose * d.gDl j * P := by
    rw [Dat.gDl, hb, Dat.gDl, Matrix.mul_add, Matrix.add_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose]
    rfl
  have hdet : (d.fr P).B.det = c ^ 2 * d.B.det := by
    show (P.transpose * d.B * P).det = _
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, ← hc]; ring
  have hS : (d.fr P).gS (P⁻¹ *ᵥ j) = (cof P).transpose * d.gS j * cof P := by
    rw [Dat.gS, hDl, cof_mul, cof_mul, cof_tr]; rfl
  have hka : (d.fr P).gka (P⁻¹ *ᵥ j) = c ^ 2 * d.gka j := by
    rw [Dat.gka, hDl, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, ← hc, Dat.gka]; ring
  have hX : (d.fr P).gX = c⁻¹ • (d.gX * P) := by
    have e : (d.fr P).D * (d.fr P).B = c • (d.D * d.B * P) := by
      show d.D * cof P * (P.transpose * d.B * P) = _
      rw [show d.D * cof P * (P.transpose * d.B * P) = d.D * (cof P * P.transpose) * d.B * P by simp only [Matrix.mul_assoc],
        cof_mul_tr, ← hc, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul]
    rw [Dat.gX, e, hdet, Dat.gX, Matrix.smul_mul, smul_smul, smul_smul]
    congr 1; field_simp
  have hr : (d.fr P).gr = c⁻¹ • (d.gr * P) := by
    have e : cof (d.fr P).D + (d.fr P).Y * (d.fr P).B = c • ((cof d.D + d.Y * d.B) * P) := by
      show cof (d.D * cof P) + d.Y * cof P * (P.transpose * d.B * P) = _
      rw [show d.Y * cof P * (P.transpose * d.B * P) = d.Y * (cof P * P.transpose) * d.B * P by simp only [Matrix.mul_assoc],
        cof_mul_tr, cof_mul, cof_cof, ← hc]
      simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.add_mul, smul_add]
    rw [Dat.gr, e, hdet, Dat.gr, Matrix.smul_mul, smul_smul, smul_smul]
    congr 1; field_simp
  have hM : P * (d.fr P).gS (P⁻¹ *ᵥ j) * P.transpose = c ^ 2 • d.gS j := by
    rw [hS, show P * ((cof P).transpose * d.gS j * cof P) * P.transpose = P * (cof P).transpose * d.gS j * (cof P * P.transpose) by
      simp only [Matrix.mul_assoc], mul_cof_tr, cof_mul_tr, ← hc, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul,
      smul_smul, sq]
  have hMt : P * ((d.fr P).gS (P⁻¹ *ᵥ j)).transpose * P.transpose = c ^ 2 • (d.gS j).transpose := by
    rw [← Matrix.transpose_smul, ← hM]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hU : (d.fr P).gU (P⁻¹ *ᵥ j) = d.gU j := by
    rw [Dat.gU, hX, cancel hc0 hM]; rfl
  have hR : (d.fr P).gr * (d.fr P).gS (P⁻¹ *ᵥ j) * (d.fr P).gr.transpose = d.gr * d.gS j * d.gr.transpose := by
    rw [hr, cancel hc0 hM]
  have hh : (d.fr P).gh (P⁻¹ *ᵥ j) = d.gh j := by
    rw [Dat.gh, ip_gen, hr, hX, cancel hc0 hMt, det_sc hc0 hc.symm, hka, Dat.gh, ip_gen]
    show d.a + _ - _ = _
    field_simp
  refine ⟨hDl, hU, hR, ?_⟩
  rw [Dat.gPsi, PsiF, hU, hR, hh, hka, hr, det_sc hc0 hc.symm, Dat.gPsi, PsiF]
  field_simp

end Three
