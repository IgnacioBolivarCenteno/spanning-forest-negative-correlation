import CoverFour.ThreeSpecial.NormalForm
import CoverFour.Positivity.LowerBound

/-!
# `E3` as a polynomial expression in 15 variables

Variables: `x u i` has the number `4 u + i`, `y j` the number `12 + j`.
-/

open Finset

namespace CoverFour.ThreeSpecial

/-- The value list of the 15 variables. -/
def vals (x : Fin 3 → Fin 4 → ℝ) (y : Fin 3 → ℝ) : List ℝ :=
  [x 0 0, x 0 1, x 0 2, x 0 3, x 1 0, x 1 1, x 1 2, x 1 3, x 2 0, x 2 1, x 2 2, x 2 3, y 0, y 1, y 2]
def X (u : Fin 3) (i : Fin 4) : PE := .v (4 * u + i)
def Y (j : Fin 3) : PE := .v (12 + j)

section
variable (x : Fin 3 → Fin 4 → ℝ) (y : Fin 3 → ℝ)
lemma den_X (u : Fin 3) (i : Fin 4) : den (vals x y) (X u i) = x u i := by fin_cases u <;> fin_cases i <;> rfl
lemma den_Y (j : Fin 3) : den (vals x y) (Y j) = y j := by fin_cases j <;> rfl

def s3 (f : Fin 3 → PE) : PE := .a (f 0) (.a (f 1) (f 2))
def s4 (f : Fin 4 → PE) : PE := .a (.a (f 0) (f 1)) (.a (f 2) (f 3))
def sq (p : PE) : PE := .m p p
lemma den_s3 (u : List ℝ) (f : Fin 3 → PE) : den u (s3 f) = ∑ j, den u (f j) := by
  simp only [s3, den, Fin.sum_univ_three]; ring
lemma den_s4 (u : List ℝ) (f : Fin 4 → PE) : den u (s4 f) = ∑ j, den u (f j) := by
  simp only [s4, den, Fin.sum_univ_four]; ring
lemma den_sq (u : List ℝ) (p : PE) : den u (sq p) = den u p ^ 2 := by simp only [sq, den]; ring

/-! ## The amplitudes -/

/-- One step of the path, from `z` through the vertex `p`; the sign is that of the direction. -/
def stp (z : Fin 4) (p : Fin 4 × Fin 4) (f : Fin 4 → ℤ) : ℤ :=
  bif p.1 == z then (bif p.2 == z then 0 else f p.2) else bif p.2 == z then -f p.1 else 0
/-- `t * or3 j p q r`, computed along the path. -/
def or3N (j : Fin 3) (p q r : Fin 4 × Fin 4) (t : ℤ) : ℤ :=
  stp 0 p fun a => stp a q fun b => bif b == 0 then 0 else stp b r fun c => bif c == j.succ && !(c == 0) && !(c == a) then t else 0
lemma or3N_one : ∀ (j : Fin 3) (p q r : Fin 4 × Fin 4), or3N j p q r 1 = or3 j p q r := by decide +kernel
lemma or3N_eq (j : Fin 3) (p q r : Fin 4 × Fin 4) (t : ℤ) : or3N j p q r t = t * or3 j p q r := by
  rw [← or3N_one]
  have h : ∀ (z : Fin 4) (p : Fin 4 × Fin 4) (f g : Fin 4 → ℤ), (∀ c, f c = t * g c) → stp z p f = t * stp z p g := by
    intro z p f g h
    unfold stp
    cases p.1 == z <;> cases p.2 == z <;> simp [h]
  refine h _ _ _ _ fun a => h _ _ _ _ fun b => ?_
  cases b == 0
  · simp only [Bool.cond_false]
    refine h _ _ _ _ fun c => ?_
    cases (c == j.succ && !(c == 0) && !(c == a)) <;> simp
  · simp

/-- The six orders. -/
def am3Z (s : Fin 3 → Ix) (j : Fin 3) (p q r : Fin 4 × Fin 4) : ℤ :=
  or3N j p q r (sg3 s e0) + or3N j p r q (sg3 s e1) + or3N j q p r (sg3 s e2)
    + or3N j q r p (sg3 s e3) + or3N j r p q (sg3 s e4) + or3N j r q p (sg3 s e5)
lemma am3_Z (s : Fin 3 → Ix) (j : Fin 3) (p q r : Fin 4 × Fin 4) : (am3 s j ![p, q, r] : ℝ) = (am3Z s j p q r : ℝ) := by
  have h : ∀ L : Fin 3 → Fin 4 × Fin 4, (or3 j (L 0) (L 1) (L 2) : ℝ) = ((or3 j (L 0) (L 1) (L 2) : ℤ) : ℝ) := by
    intro L; simp only [or3, dir3]; push_cast; rfl
  have h' : ∀ p q r, (or3 j p q r : ℝ) = ((or3 j p q r : ℤ) : ℝ) := fun p q r => h ![p, q, r]
  simp only [am3, sum_perm, am3Z, or3N_eq, h']; push_cast; rfl

def linE (u : Fin 3) (s : Ix) (f : Fin 4 → Fin 4 → PE) : PE :=
  match s with
  | .inl i => s4 fun b => .m (X u b) (f i b)
  | .inr (i, j) => f i j
lemma den_linE (u : Fin 3) (s : Ix) (f : Fin 4 → Fin 4 → PE) :
    den (vals x y) (linE u s f) = lin (x u) s fun a b => den (vals x y) (f a b) := by
  rcases s with i | ⟨i, j⟩
  · simp only [linE, den_s4, lin, den, den_X]
  · rfl

def ampE (s : Fin 3 → Ix) (j : Fin 3) : PE :=
  linE 0 (s 0) fun a b => linE 1 (s 1) fun a' b' => linE 2 (s 2) fun a'' b'' => .k (am3Z s j (a, b) (a', b') (a'', b''))
lemma den_ampE (s : Fin 3 → Ix) (j : Fin 3) : den (vals x y) (ampE s j) = amp3 x s j := by
  simp only [ampE, den_linE, amp3, am3_Z]; rfl

/-! ## Sums over the edge sets -/

/-- `∑ s, co (x u) s * f s` over the ten edge sets. -/
def ixE (u : Fin 3) (f : Ix → PE) : PE :=
  .a (s4 fun i => .m (X u i) (f (.inl i)))
    (.a (.a (.m (.m (X u 0) (X u 1)) (f (.inr (0, 1)))) (.a (.m (.m (X u 0) (X u 2)) (f (.inr (0, 2)))) (.m (.m (X u 0) (X u 3)) (f (.inr (0, 3))))))
      (.a (.m (.m (X u 1) (X u 2)) (f (.inr (1, 2)))) (.a (.m (.m (X u 1) (X u 3)) (f (.inr (1, 3)))) (.m (.m (X u 2) (X u 3)) (f (.inr (2, 3)))))))
lemma den_ixE (u : Fin 3) (f : Ix → PE) :
    den (vals x y) (ixE u f) = ∑ s : Ix, co (x u) s * den (vals x y) (f s) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [ixE, den, den_s4, den_X, Fin.sum_univ_four, co]
  simp [Fin.lt_def]
  ring

def detT (s : Fin 3 → Ix) : PE :=
  .a (bif isMatch s then .k 0 else sq (s3 fun j => .m (Y j) (ampE s j))) (s3 fun j => .m (Y j) (sq (ampE s j)))
/-- The part of `E3det` with the edge set `s0` at the first vertex, without the factor `co (x 0) s0`. -/
def detP (s0 : Ix) : PE := ixE 1 fun s1 => ixE 2 fun s2 => detT ![s0, s1, s2]
theorem den_detP : E3det x y = ∑ s0 : Ix, co (x 0) s0 * den (vals x y) (detP s0) := by
  simp only [detP, den_ixE, E3det, Finset.mul_sum]
  refine sum_congr rfl fun s0 _ => sum_congr rfl fun s1 _ => sum_congr rfl fun s2 _ => ?_
  have : den (vals x y) (detT ![s0, s1, s2]) = (if isMatch ![s0, s1, s2] then 0 else (∑ j, y j * amp3 x ![s0, s1, s2] j) ^ 2)
      + ∑ j, y j * amp3 x ![s0, s1, s2] j ^ 2 := by
    simp only [detT, den, den_s3, den_sq, den_Y, den_ampE]
    cases isMatch ![s0, s1, s2] <;> simp [den, den_s3, den_sq, den_Y, den_ampE]
  rw [this]; ring

end
end CoverFour.ThreeSpecial
