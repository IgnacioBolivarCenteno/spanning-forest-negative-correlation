import Mathlib
import Full.DetClasses
import ForestCorrelations.Matrix.PolyStability

/-!
# The forest polynomial at a terminal-supported matrix, and the Rayleigh inequality for `Wm`

For terminals `T : Fin 4 → V`, `liftS T S = sel T * S * (sel T)ᵀ` places a `4 × 4` matrix `S` on
the rows and columns of the terminals. By `det(1 + A B) = det(1 + B A)`, each forest contributes
`det(1 + S * Mk (bitsF G T F))`, so the matrix forest polynomial of forest-correlations at
`liftS T (Smat κ t)` is `PW (Wm G w T) κ t` (`PW_eq_forestPolynomial`). Their Corollary 2.4
(`forestPolynomial_Rayleigh`, valid for every real symmetric matrix) then gives `RayAll` for the
class weights of every network and every choice of terminals (`rayAll_Wm`). No condition on the
edges between terminals is needed.
-/

open Finset Function Matrix ForestCorrelations USF
open scoped Classical

namespace Full

universe u v
variable {V : Type u} {E : Type v} (G : Network V E)

/-- The indicator vectors of the four terminals, as columns. -/
noncomputable def sel (T : Fin 4 → V) : Matrix V (Fin 4) ℝ :=
  Matrix.of fun i j => (Pi.single (T j) (1 : ℝ) : V → ℝ) i

/-- A `4 × 4` matrix placed on the terminal rows and columns. -/
noncomputable def liftS (T : Fin 4 → V) (S : Matrix (Fin 4) (Fin 4) ℝ) : Matrix V V ℝ :=
  sel T * S * (sel T)ᵀ

theorem sel_transpose_mul [Fintype V] (T : Fin 4 → V) (C : Matrix V V ℝ) :
    (sel T)ᵀ * C = C.submatrix T id := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_eq_single (T i)]
  · simp [sel]
  · intro k hk
    simp [sel, Pi.single_apply, hk]

theorem submatrix_mul_sel [Fintype V] (T : Fin 4 → V) (C : Matrix V V ℝ) :
    C.submatrix T id * sel T = C.submatrix T T := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_eq_single (T j)]
  · simp [sel]
  · intro k hk
    simp [sel, Pi.single_apply, hk]

theorem connMatrix_submatrix (T : Fin 4 → V) (F : Finset E) :
    (connMatrix G F : Matrix V V ℝ).submatrix T T = Mk (bitsF G T F) := by
  ext i j
  simp only [submatrix_apply, connMatrix, of_apply, Mk]
  by_cases h : Conn G F (T i) (T j)
  · simp [h, (mkR_bitsF G T F i j).2 h]
  · have h' : ¬ mkR (bitsF G T F) i j = true := fun h' => h ((mkR_bitsF G T F i j).1 h')
    simp [h, h']

theorem partitionDet_liftS [Fintype V] (T : Fin 4 → V) (F : Finset E)
    (S : Matrix (Fin 4) (Fin 4) ℝ) :
    partitionDet G F (liftS T S) = (1 + S * Mk (bitsF G T F)).det := by
  rw [partitionDet, liftS]
  rw [Matrix.mul_assoc (sel T * S) (sel T)ᵀ, Matrix.mul_assoc (sel T) S,
    Matrix.det_one_add_mul_comm, Matrix.mul_assoc S, sel_transpose_mul, submatrix_mul_sel,
    connMatrix_submatrix]

/-- The forest polynomial at a terminal-supported matrix, grouped by class. -/
theorem forestPolynomial_liftS [Fintype V] [Fintype E] (w : E → ℝ) (T : Fin 4 → V)
    (S : Matrix (Fin 4) (Fin 4) ℝ) :
    forestPolynomial G univ w (liftS T S) =
      ∑ S6 : Finset (Fin 6), Wm G w T S6 * (1 + S * Mk S6).det := by
  unfold forestPolynomial
  simp_rw [partitionDet_liftS]
  rw [← Finset.sum_fiberwise (s := (univ : Finset E).powerset.filter (IsForest G))
    (g := bitsF G T)]
  refine Finset.sum_congr rfl fun S6 _ => ?_
  unfold Wm mass
  simp only [Finset.sum_mul]
  apply Finset.sum_congr
  · ext F
    simp only [Finset.mem_filter]
    tauto
  · intro F hF
    rw [(Finset.mem_filter.1 hF).2.2]

/-- **The class expansion.** The forest polynomial at `liftS T (Smat κ t)` is `PW`. -/
theorem PW_eq_forestPolynomial [Fintype V] [Fintype E] (w : E → ℝ) (T : Fin 4 → V)
    (κ : Fin 6 → ℝ) (t : Fin 4 → ℝ) :
    PW (Wm G w T) κ t = forestPolynomial G univ w (liftS T (Smat κ t)) := by
  rw [forestPolynomial_liftS, sum_det_eq_PW _ (fun S hS => Wm_zero G w T S hS)]

/-- Direction of `L_ab`. -/
def hv : Fin 4 → ℝ := ![1, -1, 0, 0]
/-- Direction of `L_cd`. -/
def kv : Fin 4 → ℝ := ![0, 0, 1, -1]

theorem Smat_kpq (κ : Fin 6 → ℝ) (t : Fin 4 → ℝ) (p q : ℝ) :
    Smat (kpq κ p q) t = Smat κ t + p • vecMulVec hv hv + q • vecMulVec kv kv := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [Smat, kpq, hv, kv] <;> ring

theorem Smat_transpose (κ : Fin 6 → ℝ) (t : Fin 4 → ℝ) : (Smat κ t)ᵀ = Smat κ t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Smat]

theorem liftS_vecMulVec [Fintype V] (T : Fin 4 → V) (x : Fin 4 → ℝ) :
    liftS T (vecMulVec x x) = vecMulVec (sel T *ᵥ x) (sel T *ᵥ x) := by
  rw [liftS, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

theorem liftS_add_smul [Fintype V] (T : Fin 4 → V) (A X Y : Matrix (Fin 4) (Fin 4) ℝ)
    (p q : ℝ) : liftS T (A + p • X + q • Y) = liftS T A + p • liftS T X + q • liftS T Y := by
  simp only [liftS, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem liftS_isSymm [Fintype V] (T : Fin 4 → V) (κ : Fin 6 → ℝ) (t : Fin 4 → ℝ) :
    (liftS T (Smat κ t)).IsSymm := by
  rw [Matrix.IsSymm, liftS, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Smat_transpose, Matrix.mul_assoc]

/-- **The Rayleigh inequality for the class weights** of every network with nonnegative weights,
for every choice of four terminals. -/
theorem rayAll_Wm [Fintype V] [Fintype E] (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (T : Fin 4 → V) :
    RayAll (Wm G w T) := by
  intro κ t
  set A := liftS T (Smat κ t) with hA
  set x := sel T *ᵥ hv
  set y := sel T *ᵥ kv
  have e : ∀ p q : ℝ, PW (Wm G w T) (kpq κ p q) t =
      forestPolynomial G univ w (A + p • vecMulVec x x + q • vecMulVec y y) := by
    intro p q
    rw [PW_eq_forestPolynomial, Smat_kpq, liftS_add_smul, liftS_vecMulVec, liftS_vecMulVec]
  have key := forestPolynomial_Rayleigh G univ w (fun e _ => hw e) A (liftS_isSymm T κ t) x y
  simp only at key
  rw [e 0 0, e 1 0, e 0 1, e 1 1]
  simp only [zero_smul, one_smul, add_zero]
  exact key

end Full
