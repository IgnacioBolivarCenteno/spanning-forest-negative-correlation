import Stars.Statements
import ThreeVertices.TableProduct

/-!
# Four or more leaves, left side

After four or more `top`s only the entry 0 of the table can be nonzero, so the gap is 0.
-/

open KGW
namespace Stars
open Three

/-- `Deg n f`: the function `f` of the hub spokes has degree less than `n`; `Deg 0` means `f = 0`. -/
def Deg : ℕ → ((Fin 4 → ℝ) → ℝ) → Prop
  | 0, f => ∀ q, f q = 0
  | n + 1, f => ∀ p, Deg n fun q => f (q + p) - f q

theorem Deg.congr {n : ℕ} {f g : (Fin 4 → ℝ) → ℝ} (h : Deg n f) (e : ∀ q, f q = g q) : Deg n g := by
  rwa [show g = f from funext fun q => (e q).symm]

theorem Deg.succ {n : ℕ} : ∀ {f : (Fin 4 → ℝ) → ℝ}, Deg n f → Deg (n + 1) f := by
  induction n with
  | zero => intro f h p q; simp only [Deg] at h ⊢; rw [h, h]; ring
  | succ n ih => intro f h p; exact ih (h p)

theorem Deg.mono {n m : ℕ} (hnm : n ≤ m) {f : (Fin 4 → ℝ) → ℝ} (h : Deg n f) : Deg m f := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact ih.succ

theorem Deg.add {n : ℕ} : ∀ {f g : (Fin 4 → ℝ) → ℝ}, Deg n f → Deg n g → Deg n fun q => f q + g q := by
  induction n with
  | zero => intro f g hf hg q; simp only [Deg] at hf hg; simp only [hf, hg, add_zero]
  | succ n ih => intro f g hf hg p; exact (ih (hf p) (hg p)).congr fun q => by ring

theorem Deg.mul {n : ℕ} {f : (Fin 4 → ℝ) → ℝ} (hf : Deg n f) (c : ℝ) : Deg n fun q => c * f q := by
  induction n generalizing f with
  | zero => intro q; simp only [Deg] at hf; simp only [hf, mul_zero]
  | succ n ih => intro p; exact (ih (hf p)).congr fun q => by ring

theorem Deg.coord_mul {n : ℕ} {f : (Fin 4 → ℝ) → ℝ} (hf : Deg n f) (i : Fin 4) : Deg (n + 1) fun q => q i * f q :=
      by
  induction n generalizing f with
  | zero => intro p q; simp only [Deg] at hf; simp only [hf]; ring
  | succ n ih =>
    intro p
    refine Deg.congr ((ih (hf p)).add ((hf.add (hf p).succ).mul (p i))) fun q => ?_
    simp only [Pi.add_apply]; ring

theorem deg_const {f : (Fin 4 → ℝ) → ℝ} (c : ℝ) (h : ∀ q, f q = c) : Deg 1 f := by
  intro p q; simp only [h]; ring

theorem deg_coord (i : Fin 4) : Deg 2 fun q => q i :=
  ((deg_const (f := fun _ => 1) 1 fun _ => rfl).coord_mul i).congr fun q => by ring

theorem deg_diff {n m : ℕ} {f : (Fin 4 → ℝ) → ℝ} (h : Deg (n - m) f) (p : Fin 4 → ℝ) :
    Deg (n - (m + 1)) fun q => f (q + p) - f q := by
  rcases Nat.lt_or_ge m n with h1 | h1
  · obtain ⟨k, hk⟩ : ∃ k, n - m = k + 1 := ⟨n - m - 1, by omega⟩
    rw [hk] at h
    rw [show n - (m + 1) = k by omega]; exact h p
  · rw [show n - m = 0 by omega] at h
    rw [show n - (m + 1) = 0 by omega]
    intro q; simp only [Deg] at h; change f (q + p) - f q = 0; rw [h, h]; ring

/-- Degrees of the entries after `m` steps: less than the rank of the partition plus two, minus `m`. -/
structure Cl (m : ℕ) (Y : (Fin 4 → ℝ) → Tab) : Prop where
  h14 : Deg (2 - m) fun q => Y q 14
  h4 : Deg (3 - m) fun q => Y q 4
  h7 : Deg (3 - m) fun q => Y q 7
  h10 : Deg (3 - m) fun q => Y q 10
  h11 : Deg (3 - m) fun q => Y q 11
  h12 : Deg (3 - m) fun q => Y q 12
  h13 : Deg (3 - m) fun q => Y q 13
  h1 : Deg (4 - m) fun q => Y q 1
  h2 : Deg (4 - m) fun q => Y q 2
  h3 : Deg (4 - m) fun q => Y q 3
  h5 : Deg (4 - m) fun q => Y q 5
  h6 : Deg (4 - m) fun q => Y q 6
  h8 : Deg (4 - m) fun q => Y q 8
  h9 : Deg (4 - m) fun q => Y q 9
  h0 : Deg (5 - m) fun q => Y q 0

theorem cl_zero : Cl 0 Lam := by
  constructor
  · exact Deg.congr ((deg_const 1 fun _ => rfl).succ.add (((deg_coord 0).add (deg_coord 1)).add ((deg_coord 2).add
      (deg_coord 3)))) fun q => by
      simp only [Lam, tot, Matrix.cons_val] <;> ring
  · exact ((deg_coord 1).coord_mul 0).congr fun q => by
      simp only [Lam, Matrix.cons_val] <;> ring
  · exact ((deg_coord 2).coord_mul 0).congr fun q => by
      simp only [Lam, Matrix.cons_val] <;> ring
  · exact ((deg_coord 2).coord_mul 1).congr fun q => by
      simp only [Lam, Matrix.cons_val] <;> ring
  · exact ((deg_coord 3).coord_mul 0).congr fun q => by
      simp only [Lam, Matrix.cons_val] <;> ring
  · exact ((deg_coord 3).coord_mul 1).congr fun q => by
      simp only [Lam, Matrix.cons_val] <;> ring
  · exact ((deg_coord 3).coord_mul 2).congr fun q => by
      simp only [Lam, Matrix.cons_val] <;> ring
  · exact (((deg_coord 2).coord_mul 1).coord_mul 0).congr fun q => by
      simp only [Lam, Matrix.cons_val] <;> ring
  · exact (((deg_coord 3).coord_mul 1).coord_mul 0).congr fun q => by
      simp only [Lam, Matrix.cons_val] <;> ring
  · exact Deg.mono (Nat.zero_le _) fun q => by simp [Lam]
  · exact (((deg_coord 3).coord_mul 2).coord_mul 0).congr fun q => by
      simp only [Lam, Matrix.cons_val] <;> ring
  · exact Deg.mono (Nat.zero_le _) fun q => by simp [Lam]
  · exact Deg.mono (Nat.zero_le _) fun q => by simp [Lam]
  · exact (((deg_coord 3).coord_mul 2).coord_mul 1).congr fun q => by
      simp only [Lam, Matrix.cons_val] <;> ring
  · exact ((((deg_coord 3).coord_mul 2).coord_mul 1).coord_mul 0).congr fun q => by
      simp only [Lam, Matrix.cons_val] <;> ring

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

set_option maxHeartbeats 2000000 in
theorem Cl.step {m : ℕ} {Y : (Fin 4 → ℝ) → Tab} (h : Cl m Y) {p : Fin 4 → ℝ} (hr : 1 + tot p ≠ 0) :
    Cl (m + 1) fun q => Y (q + p) - (1 / (1 + tot p)) • tmul (Lam p) (Y q) := by
  have L3 : Lam p 3 = 0 := rfl
  have L6 : Lam p 6 = 0 := rfl
  have L8 : Lam p 8 = 0 := rfl
  have L14 : Lam p 14 = 1 + tot p := rfl
  have entry14 : ∀ q, (Y (q + p) - (1 / (1 + tot p)) • tmul (Lam p) (Y q)) 14 = Y (q + p) 14 - 1 / (1 + tot p) *
      ((Lam p 14) * Y q 14) := fun q => by
    rw [tmul_eq]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val] <;> ring
  have entry4 : ∀ q, (Y (q + p) - (1 / (1 + tot p)) • tmul (Lam p) (Y q)) 4 = Y (q + p) 4 - 1 / (1 + tot p) *
      ((Lam p 14) * Y q 4 + (Lam p 4) * Y q 14) := fun q => by
    rw [tmul_eq]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val] <;> ring
  have entry7 : ∀ q, (Y (q + p) - (1 / (1 + tot p)) • tmul (Lam p) (Y q)) 7 = Y (q + p) 7 - 1 / (1 + tot p) *
      ((Lam p 14) * Y q 7 + (Lam p 7) * Y q 14) := fun q => by
    rw [tmul_eq]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val] <;> ring
  have entry10 : ∀ q, (Y (q + p) - (1 / (1 + tot p)) • tmul (Lam p) (Y q)) 10 = Y (q + p) 10 - 1 / (1 + tot p) *
      ((Lam p 14) * Y q 10 + (Lam p 10) * Y q 14) := fun q => by
    rw [tmul_eq]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val] <;> ring
  have entry11 : ∀ q, (Y (q + p) - (1 / (1 + tot p)) • tmul (Lam p) (Y q)) 11 = Y (q + p) 11 - 1 / (1 + tot p) *
      ((Lam p 14) * Y q 11 + (Lam p 11) * Y q 14) := fun q => by
    rw [tmul_eq]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val] <;> ring
  have entry12 : ∀ q, (Y (q + p) - (1 / (1 + tot p)) • tmul (Lam p) (Y q)) 12 = Y (q + p) 12 - 1 / (1 + tot p) *
      ((Lam p 14) * Y q 12 + (Lam p 12) * Y q 14) := fun q => by
    rw [tmul_eq]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val] <;> ring
  have entry13 : ∀ q, (Y (q + p) - (1 / (1 + tot p)) • tmul (Lam p) (Y q)) 13 = Y (q + p) 13 - 1 / (1 + tot p) *
      ((Lam p 14) * Y q 13 + (Lam p 13) * Y q 14) := fun q => by
    rw [tmul_eq]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val] <;> ring
  have entry1 : ∀ q, (Y (q + p) - (1 / (1 + tot p)) • tmul (Lam p) (Y q)) 1 = Y (q + p) 1 - 1 / (1 + tot p) *
      ((Lam p 14) * Y q 1 + (Lam p 7 + Lam p 10) * Y q 4 + (Lam p 4 + Lam p 10) * Y q 7 + (Lam p 4 + Lam p 7) * Y q
      10 + (Lam p 1) * Y q 14) := fun q => by
    rw [tmul_eq]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val] <;> ring
  have entry2 : ∀ q, (Y (q + p) - (1 / (1 + tot p)) • tmul (Lam p) (Y q)) 2 = Y (q + p) 2 - 1 / (1 + tot p) *
      ((Lam p 14) * Y q 2 + (Lam p 11 + Lam p 12) * Y q 4 + (Lam p 4 + Lam p 12) * Y q 11 + (Lam p 4 + Lam p 11) *
      Y q 12 + (Lam p 2) * Y q 14) := fun q => by
    rw [tmul_eq]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val] <;> ring
  have entry3 : ∀ q, (Y (q + p) - (1 / (1 + tot p)) • tmul (Lam p) (Y q)) 3 = Y (q + p) 3 - 1 / (1 + tot p) *
      ((Lam p 14) * Y q 3 + (Lam p 13) * Y q 4 + (Lam p 4) * Y q 13 + (Lam p 3) * Y q 14) := fun q => by
    rw [tmul_eq]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val] <;> ring
  have entry5 : ∀ q, (Y (q + p) - (1 / (1 + tot p)) • tmul (Lam p) (Y q)) 5 = Y (q + p) 5 - 1 / (1 + tot p) *
      ((Lam p 14) * Y q 5 + (Lam p 11 + Lam p 13) * Y q 7 + (Lam p 7 + Lam p 13) * Y q 11 + (Lam p 7 + Lam p 11) *
      Y q 13 + (Lam p 5) * Y q 14) := fun q => by
    rw [tmul_eq]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val] <;> ring
  have entry6 : ∀ q, (Y (q + p) - (1 / (1 + tot p)) • tmul (Lam p) (Y q)) 6 = Y (q + p) 6 - 1 / (1 + tot p) *
      ((Lam p 14) * Y q 6 + (Lam p 12) * Y q 7 + (Lam p 7) * Y q 12 + (Lam p 6) * Y q 14) := fun q => by
    rw [tmul_eq]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val] <;> ring
  have entry8 : ∀ q, (Y (q + p) - (1 / (1 + tot p)) • tmul (Lam p) (Y q)) 8 = Y (q + p) 8 - 1 / (1 + tot p) *
      ((Lam p 14) * Y q 8 + (Lam p 11) * Y q 10 + (Lam p 10) * Y q 11 + (Lam p 8) * Y q 14) := fun q => by
    rw [tmul_eq]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val] <;> ring
  have entry9 : ∀ q, (Y (q + p) - (1 / (1 + tot p)) • tmul (Lam p) (Y q)) 9 = Y (q + p) 9 - 1 / (1 + tot p) *
      ((Lam p 14) * Y q 9 + (Lam p 12 + Lam p 13) * Y q 10 + (Lam p 10 + Lam p 13) * Y q 12 + (Lam p 10 + Lam p 12)
      * Y q 13 + (Lam p 9) * Y q 14) := fun q => by
    rw [tmul_eq]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val] <;> ring
  have entry0 : ∀ q, (Y (q + p) - (1 / (1 + tot p)) • tmul (Lam p) (Y q)) 0 = Y (q + p) 0 - 1 / (1 + tot p) *
      ((Lam p 14) * Y q 0 + (Lam p 11 + Lam p 12 + Lam p 13) * Y q 1 + (Lam p 7 + Lam p 10 + Lam p 13) * Y q 2 +
      (Lam p 7 + Lam p 10 + Lam p 11 + Lam p 12) * Y q 3 + (Lam p 5 + Lam p 6 + Lam p 8 + Lam p 9) * Y q 4 + (Lam p
      4 + Lam p 10 + Lam p 12) * Y q 5 + (Lam p 4 + Lam p 10 + Lam p 11 + Lam p 13) * Y q 6 + (Lam p 2 + Lam p 3 +
      Lam p 8 + Lam p 9) * Y q 7 + (Lam p 4 + Lam p 7 + Lam p 12 + Lam p 13) * Y q 8 + (Lam p 4 + Lam p 7 + Lam p
      11) * Y q 9 + (Lam p 2 + Lam p 3 + Lam p 5 + Lam p 6) * Y q 10 + (Lam p 1 + Lam p 3 + Lam p 6 + Lam p 9) * Y
      q 11 + (Lam p 1 + Lam p 3 + Lam p 5 + Lam p 8) * Y q 12 + (Lam p 1 + Lam p 2 + Lam p 6 + Lam p 8) * Y q 13 +
      (Lam p 0) * Y q 14) := fun q => by
    rw [tmul_eq]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val] <;> ring
  constructor
  · refine Deg.congr (deg_diff h.h14 p) fun q => ?_
    simp only [entry14, L3, L6, L8, L14]
    field_simp <;> ring
  · refine Deg.congr ((deg_diff h.h4 p).add
        (((h.h14).mono (by omega)).mul (-(1 / (1 + tot p)) * (Lam p 4)))) fun q => ?_
    simp only [entry4, L3, L6, L8, L14]
    field_simp <;> ring
  · refine Deg.congr ((deg_diff h.h7 p).add
        (((h.h14).mono (by omega)).mul (-(1 / (1 + tot p)) * (Lam p 7)))) fun q => ?_
    simp only [entry7, L3, L6, L8, L14]
    field_simp <;> ring
  · refine Deg.congr ((deg_diff h.h10 p).add
        (((h.h14).mono (by omega)).mul (-(1 / (1 + tot p)) * (Lam p 10)))) fun q => ?_
    simp only [entry10, L3, L6, L8, L14]
    field_simp <;> ring
  · refine Deg.congr ((deg_diff h.h11 p).add
        (((h.h14).mono (by omega)).mul (-(1 / (1 + tot p)) * (Lam p 11)))) fun q => ?_
    simp only [entry11, L3, L6, L8, L14]
    field_simp <;> ring
  · refine Deg.congr ((deg_diff h.h12 p).add
        (((h.h14).mono (by omega)).mul (-(1 / (1 + tot p)) * (Lam p 12)))) fun q => ?_
    simp only [entry12, L3, L6, L8, L14]
    field_simp <;> ring
  · refine Deg.congr ((deg_diff h.h13 p).add
        (((h.h14).mono (by omega)).mul (-(1 / (1 + tot p)) * (Lam p 13)))) fun q => ?_
    simp only [entry13, L3, L6, L8, L14]
    field_simp <;> ring
  · refine Deg.congr (((((deg_diff h.h1 p).add
        (((h.h14).mono (by omega)).mul (-(1 / (1 + tot p)) * (Lam p 1)))).add
        (((h.h4).mono (by omega)).mul (-(1 / (1 + tot p)) * (Lam p 7 + Lam p 10)))).add
        (((h.h7).mono (by omega)).mul (-(1 / (1 + tot p)) * (Lam p 4 + Lam p 10)))).add
        (((h.h10).mono (by omega)).mul (-(1 / (1 + tot p)) * (Lam p 4 + Lam p 7)))) fun q => ?_
    simp only [entry1, L3, L6, L8, L14]
    field_simp <;> ring
  · refine Deg.congr (((((deg_diff h.h2 p).add
        (((h.h14).mono (by omega)).mul (-(1 / (1 + tot p)) * (Lam p 2)))).add
        (((h.h4).mono (by omega)).mul (-(1 / (1 + tot p)) * (Lam p 11 + Lam p 12)))).add
        (((h.h11).mono (by omega)).mul (-(1 / (1 + tot p)) * (Lam p 4 + Lam p 12)))).add
        (((h.h12).mono (by omega)).mul (-(1 / (1 + tot p)) * (Lam p 4 + Lam p 11)))) fun q => ?_
    simp only [entry2, L3, L6, L8, L14]
    field_simp <;> ring
  · refine Deg.congr (((deg_diff h.h3 p).add
        (((h.h4).mono (by omega)).mul (-(1 / (1 + tot p)) * (Lam p 13)))).add
        (((h.h13).mono (by omega)).mul (-(1 / (1 + tot p)) * (Lam p 4)))) fun q => ?_
    simp only [entry3, L3, L6, L8, L14]
    field_simp <;> ring
  · refine Deg.congr (((((deg_diff h.h5 p).add
        (((h.h14).mono (by omega)).mul (-(1 / (1 + tot p)) * (Lam p 5)))).add
        (((h.h7).mono (by omega)).mul (-(1 / (1 + tot p)) * (Lam p 11 + Lam p 13)))).add
        (((h.h11).mono (by omega)).mul (-(1 / (1 + tot p)) * (Lam p 7 + Lam p 13)))).add
        (((h.h13).mono (by omega)).mul (-(1 / (1 + tot p)) * (Lam p 7 + Lam p 11)))) fun q => ?_
    simp only [entry5, L3, L6, L8, L14]
    field_simp <;> ring
  · refine Deg.congr (((deg_diff h.h6 p).add
        (((h.h7).mono (by omega)).mul (-(1 / (1 + tot p)) * (Lam p 12)))).add
        (((h.h12).mono (by omega)).mul (-(1 / (1 + tot p)) * (Lam p 7)))) fun q => ?_
    simp only [entry6, L3, L6, L8, L14]
    field_simp <;> ring
  · refine Deg.congr (((deg_diff h.h8 p).add
        (((h.h10).mono (by omega)).mul (-(1 / (1 + tot p)) * (Lam p 11)))).add
        (((h.h11).mono (by omega)).mul (-(1 / (1 + tot p)) * (Lam p 10)))) fun q => ?_
    simp only [entry8, L3, L6, L8, L14]
    field_simp <;> ring
  · refine Deg.congr (((((deg_diff h.h9 p).add
        (((h.h14).mono (by omega)).mul (-(1 / (1 + tot p)) * (Lam p 9)))).add
        (((h.h10).mono (by omega)).mul (-(1 / (1 + tot p)) * (Lam p 12 + Lam p 13)))).add
        (((h.h12).mono (by omega)).mul (-(1 / (1 + tot p)) * (Lam p 10 + Lam p 13)))).add
        (((h.h13).mono (by omega)).mul (-(1 / (1 + tot p)) * (Lam p 10 + Lam p 12)))) fun q => ?_
    simp only [entry9, L3, L6, L8, L14]
    field_simp <;> ring
  · refine Deg.congr (((((((((((((((deg_diff h.h0 p).add
        (((h.h14).mono (by omega)).mul (-(1 / (1 + tot p)) * (Lam p 0)))).add
        (((h.h4).mono (by omega)).mul (-(1 / (1 + tot p)) * (Lam p 5 + Lam p 9)))).add
        (((h.h7).mono (by omega)).mul (-(1 / (1 + tot p)) * (Lam p 2 + Lam p 9)))).add
        (((h.h10).mono (by omega)).mul (-(1 / (1 + tot p)) * (Lam p 2 + Lam p 5)))).add
        (((h.h11).mono (by omega)).mul (-(1 / (1 + tot p)) * (Lam p 1 + Lam p 9)))).add
        (((h.h12).mono (by omega)).mul (-(1 / (1 + tot p)) * (Lam p 1 + Lam p 5)))).add
        (((h.h13).mono (by omega)).mul (-(1 / (1 + tot p)) * (Lam p 1 + Lam p 2)))).add
        (((h.h1).mono (by omega)).mul (-(1 / (1 + tot p)) * (Lam p 11 + Lam p 12 + Lam p 13)))).add
        (((h.h2).mono (by omega)).mul (-(1 / (1 + tot p)) * (Lam p 7 + Lam p 10 + Lam p 13)))).add
        (((h.h3).mono (by omega)).mul (-(1 / (1 + tot p)) * (Lam p 7 + Lam p 10 + Lam p 11 + Lam p 12)))).add
        (((h.h5).mono (by omega)).mul (-(1 / (1 + tot p)) * (Lam p 4 + Lam p 10 + Lam p 12)))).add
        (((h.h6).mono (by omega)).mul (-(1 / (1 + tot p)) * (Lam p 4 + Lam p 10 + Lam p 11 + Lam p 13)))).add
        (((h.h8).mono (by omega)).mul (-(1 / (1 + tot p)) * (Lam p 4 + Lam p 7 + Lam p 12 + Lam p 13)))).add
        (((h.h9).mono (by omega)).mul (-(1 / (1 + tot p)) * (Lam p 4 + Lam p 7 + Lam p 11)))) fun q => ?_
    simp only [entry0, L3, L6, L8, L14]
    field_simp <;> ring

theorem cl_tops : ∀ ps : List (Fin 4 → ℝ), (∀ p ∈ ps, ∀ i, 0 ≤ p i) → Cl ps.length (tabOp (ps.map Op.top))
  | [], _ => cl_zero
  | p :: ps, h => by
    have hp := h p (by simp)
    refine (cl_tops ps fun p' hp' => h p' (by simp [hp'])).step (p := p) ?_
    have h0 := hp 0; have h1 := hp 1; have h2 := hp 2; have h3 := hp 3
    unfold tot; positivity

/-- The left side of the base identity for four or more leaves. -/
theorem left_zero (ps : List (Fin 4 → ℝ)) (hl : 4 ≤ ps.length) (h : ∀ p ∈ ps, ∀ i, 0 ≤ p i) (E q : Fin 4 → ℝ) :
    QE E (tabOp (ps.map Op.top) q) = 0 := by
  have c := cl_tops ps h
  have z : ∀ {n k}, n - ps.length = 0 → Deg (n - ps.length) (fun q => tabOp (ps.map Op.top) q k) →
      tabOp (ps.map Op.top) q k = 0 := fun e d => by rw [e] at d; exact d q
  have z14 := z (by omega) c.h14
  have z4 := z (by omega) c.h4
  have z7 := z (by omega) c.h7
  have z10 := z (by omega) c.h10
  have z11 := z (by omega) c.h11
  have z12 := z (by omega) c.h12
  have z13 := z (by omega) c.h13
  have z1 := z (by omega) c.h1
  have z2 := z (by omega) c.h2
  have z3 := z (by omega) c.h3
  have z5 := z (by omega) c.h5
  have z6 := z (by omega) c.h6
  have z8 := z (by omega) c.h8
  have z9 := z (by omega) c.h9
  simp only [QE, z14, z4, z7, z10, z11, z12, z13, z1, z2, z3, z5, z6, z8, z9] <;> ring

end Stars
