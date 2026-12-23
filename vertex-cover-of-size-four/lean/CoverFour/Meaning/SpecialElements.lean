import CoverFour.Model
import Mathlib.Tactic

/-!
# Sums over one, two, three special elements of a list

`o x` is the operator of an ordinary element. `S1, S2, S3` are the sums over the choices of 1, 2, 3 special elements, by recursion on the
list; `sum_S1, sum_S2, sum_S3` turn sums over `Fin N` into them.
-/

open Finset

namespace CoverFour.Automaton

section
variable {ι M : Type*} [AddCommMonoid M] (o : ι → M →+ M)

def Bo (l : List ι) (m : M) : M := l.foldr (fun x m => o x m) m
def S1 (F : ι → M) : List ι → M
  | [] => 0
  | x :: l => Bo o l (F x) + o x (S1 F l)
def S2 (F : ι → ι → M) : List ι → M
  | [] => 0
  | x :: l => S1 o (F x) l + o x (S2 F l)
def S3 (F : ι → ι → ι → M) : List ι → M
  | [] => 0
  | x :: l => S2 o (F x) l + o x (S3 F l)
@[simp] theorem Bo_nil (m : M) : Bo o [] m = m := rfl
@[simp] theorem Bo_cons (x : ι) (l : List ι) (m : M) : Bo o (x :: l) m = o x (Bo o l m) := rfl
theorem Bo_add (l : List ι) (m m' : M) : Bo o l (m + m') = Bo o l m + Bo o l m' := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]
theorem Bo_zero (l : List ι) : Bo o l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

/-- The elements outside `X`. -/
def rst {N : ℕ} (I : Fin N → ι) (X : Finset (Fin N)) : List ι := ((List.finRange N).filter (· ∉ X)).map I

variable {N : ℕ} (I : Fin (N + 1) → ι)
theorem rst_e : rst I ∅ = I 0 :: rst (I ∘ Fin.succ) ∅ := by
  simp [rst, List.finRange_succ]
theorem rst_0 (X : Finset (Fin (N + 1))) (Y : Finset (Fin N)) (h : ∀ w, Fin.succ w ∈ X ↔ w ∈ Y) (h0 : 0 ∈ X) :
    rst I X = rst (I ∘ Fin.succ) Y := by
  simp only [rst, List.finRange_succ, List.filter_cons, h0, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false,
    List.filter_map, List.map_map]
  congr 1
  refine List.filter_congr fun w _ => ?_
  simp [h]
theorem rst_1 (X : Finset (Fin (N + 1))) (Y : Finset (Fin N)) (h : ∀ w, Fin.succ w ∈ X ↔ w ∈ Y) (h0 : 0 ∉ X) :
    rst I X = I 0 :: rst (I ∘ Fin.succ) Y := by
  simp only [rst, List.finRange_succ, List.filter_cons, h0, not_false_eq_true, decide_true, ite_true,
    List.filter_map, List.map_map, List.map_cons]
  congr 2
  refine List.filter_congr fun w _ => ?_
  simp [h]
end

section
variable {ι M : Type*} [AddCommMonoid M] (o : ι → M →+ M)

theorem sum_S1 {N : ℕ} (I : Fin N → ι) (F : ι → M) : ∑ u, Bo o (rst I {u}) (F (I u)) = S1 o F (rst I ∅) := by
  induction N with
  | zero => simp [rst, S1]
  | succ N ih =>
    rw [Fin.sum_univ_succ, rst_e, S1, ← ih, map_sum, rst_0 I {0} ∅ (by simp) (by simp)]
    congr 1
    refine sum_congr rfl fun u _ => ?_
    rw [rst_1 I {u.succ} {u} (by simp) (by simp [eq_comm, Fin.succ_ne_zero])]
    rfl

theorem sum_S2 {N : ℕ} (I : Fin N → ι) (F : ι → ι → M) :
    ∑ u, ∑ v, (if u < v then Bo o (rst I {u, v}) (F (I u) (I v)) else 0) = S2 o F (rst I ∅) := by
  induction N with
  | zero => simp [rst, S2]
  | succ N ih =>
    rw [Fin.sum_univ_succ, rst_e, S2, ← ih, ← sum_S1, map_sum]
    congr 1
    · rw [Fin.sum_univ_succ, ite_eq_right (lt_irrefl _), zero_add]
      refine sum_congr rfl fun v _ => ?_
      rw [ite_eq_left (Fin.succ_pos v), rst_0 I {0, v.succ} {v} (by simp [Fin.succ_ne_zero]) (by simp)]
      rfl
    · refine sum_congr rfl fun u _ => ?_
      rw [Fin.sum_univ_succ, ite_eq_right (Fin.not_lt_zero _), zero_add, map_sum]
      refine sum_congr rfl fun v _ => ?_
      simp only [Fin.succ_lt_succ_iff]
      split_ifs
      · rw [rst_1 I {u.succ, v.succ} {u, v} (by simp) (by simp [eq_comm, Fin.succ_ne_zero])]
        rfl
      · simp

theorem sum_S3 {N : ℕ} (I : Fin N → ι) (F : ι → ι → ι → M) :
    ∑ u, ∑ v, ∑ t, (if u < v ∧ v < t then Bo o (rst I {u, v, t}) (F (I u) (I v) (I t)) else 0) = S3 o F (rst I ∅) := by
  induction N with
  | zero => simp [rst, S3]
  | succ N ih =>
    rw [Fin.sum_univ_succ, rst_e, S3, ← ih, ← sum_S2, map_sum]
    congr 1
    · rw [Fin.sum_univ_succ]
      simp only [lt_irrefl, false_and, ite_false, sum_const_zero, zero_add]
      refine sum_congr rfl fun v _ => ?_
      rw [Fin.sum_univ_succ, ite_eq_right (by simp), zero_add]
      refine sum_congr rfl fun t _ => ?_
      simp only [Fin.succ_lt_succ_iff, Fin.succ_pos, true_and]
      split_ifs
      · rw [rst_0 I {0, v.succ, t.succ} {v, t} (by simp [Fin.succ_ne_zero]) (by simp)]
        rfl
      · rfl
    · refine sum_congr rfl fun u _ => ?_
      rw [Fin.sum_univ_succ]
      simp only [Fin.not_lt_zero, false_and, ite_false, sum_const_zero, zero_add]
      rw [map_sum]
      refine sum_congr rfl fun v _ => ?_
      rw [Fin.sum_univ_succ, ite_eq_right (by simp), zero_add, map_sum]
      refine sum_congr rfl fun t _ => ?_
      simp only [Fin.succ_lt_succ_iff]
      split_ifs
      · rw [rst_1 I {u.succ, v.succ, t.succ} {u, v, t} (by simp) (by simp [eq_comm, Fin.succ_ne_zero])]
        rfl
      · simp
end
end CoverFour.Automaton
