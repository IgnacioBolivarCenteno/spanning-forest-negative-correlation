import CoverFour.Meaning.RunAsSum
import CoverFour.Automaton.Formulas

/-!
# The tables `st0` and `yR` are `att` and `cl`
-/

open Finset

set_option maxRecDepth 100000
namespace CoverFour.Automaton
open En

/-- Pairwise comparison of two lists. -/
def pw {α β : Type} (p : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: l, b :: m => p a b && pw p l m
  | _, _ => false
theorem pw_sum {α β : Type} {R : Type*} [AddCommMonoid R] (p : α → β → Bool) (f : α → R) (g : β → R) (h : ∀ a b, p a b = true → f a = g b) :
    ∀ (l : List α) (m : List β), pw p l m = true → (l.map f).sum = (m.map g).sum
  | [], [], _ => rfl
  | a :: l, b :: m, h1 => by
    rw [pw, Bool.and_eq_true] at h1
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, h a b h1.1, pw_sum p f g h l m h1.2]
  | [], _ :: _, h1 => by simp [pw] at h1
  | _ :: _, [], h1 => by simp [pw] at h1

/-- The code of a set of places. -/
def cdS {p : ℕ} (S : Finset (Fin p)) : ℕ := ∑ i ∈ S, 3 ^ (i : ℕ)
/-- All sets of terminals, by size. -/
def subs5 : List (Finset (Fin 5)) := [∅, {0}, {1}, {2}, {3}, {4}, {0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {3, 4},
  {0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 2, 3}, {0, 2, 4}, {0, 3, 4}, {1, 2, 3}, {1, 2, 4}, {1, 3, 4}, {2, 3, 4},
  {0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 3, 4}, {0, 2, 3, 4}, {1, 2, 3, 4}, {0, 1, 2, 3, 4}]
def subs3 : List (Finset (Fin 3)) := [∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}]
theorem sum_subs5 {R : Type*} [AddCommMonoid R] (f : Finset (Fin 5) → R) : ∑ S, f S = (subs5.map f).sum := by
  have h : (univ : Finset (Finset (Fin 5))) = subs5.toFinset := by decide +kernel
  rw [h, List.sum_toFinset _ (by decide +kernel)]
theorem sum_subs3 {R : Type*} [AddCommMonoid R] (f : Finset (Fin 3) → R) : ∑ S, f S = (subs3.map f).sum := by
  have h : (univ : Finset (Finset (Fin 3))) = subs3.toFinset := by decide +kernel
  rw [h, List.sum_toFinset _ (by decide +kernel)]
theorem sum_filter_list {α R : Type*} [AddCommMonoid R] (l : List α) (p : α → Prop) [DecidablePred p] (f : α → R) :
    (l.map fun a => if p a then f a else 0).sum = ((l.filter p).map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h, ih]

theorem dg_cdS : ∀ (S : Finset (Fin 5)) (i : Fin 5), dg (cdS S) i = if i ∈ S then 1 else 0 := by decide +kernel
theorem dg_cdS3 : ∀ (S : Finset (Fin 3)), (∀ i : Fin 3, dg (cdS S) i.castSucc.castSucc = if i ∈ S then 1 else 0) ∧ dg (cdS S) 3 = 0 ∧ dg (cdS S) 4 = 0 := by
  decide +kernel

section
variable {R : Type*} [CommRing R]
theorem mon_cdS (x : Fin 5 → R) (S : Finset (Fin 5)) : mon x (cdS S) = ∏ i ∈ S, x i := by
  simp [mon, dg_cdS, pow_ite]
theorem mon_cdS3 (y : Fin 3 → R) (S : Finset (Fin 3)) : mon (Formulas.yv y) (cdS S) = ∏ i ∈ S, y i := by
  obtain ⟨h, h3, h4⟩ := dg_cdS3 S
  have e : ∏ i ∈ S, y i = ∏ i : Fin 3, y i ^ (if i ∈ S then 1 else 0) := by simp [pow_ite]
  rw [e, mon, Fin.prod_univ_five, h3, h4, Fin.prod_univ_three, ← h 0, ← h 1, ← h 2]
  simp [Formulas.yv]
end

/-! ## C0 -/

def m0 (a : ℕ) (S : Finset (Fin 5)) (e : En) : Bool := !e.s && Nat.beq e.c (cdS S) && decide (joinS (lab a) S = lab e.t)
theorem chk0 : ((List.range 52).all fun a => pw (m0 a) (subs5.filter fun S => Trv (lab a) S) (st0.getD a [])) = true := by decide +kernel
theorem C0 {R : Type*} [CommRing R] (x : Fin 5 → R) (F : Lb → R) (a : ℕ) (ha : a < 52) :
    att x F (lab a) = sum1 x st0 a fun t => F (lab t) := by
  have h := List.all_eq_true.mp chk0 a (List.mem_range.mpr ha)
  rw [att, sum_subs5, sum_filter_list]
  refine pw_sum _ _ _ (fun S e he => ?_) _ _ h
  simp only [m0, Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq, Bool.not_eq_true'] at he
  rw [En.val_eq, he.1.1, he.1.2, mon_cdS, he.2]; simp [sg]

/-! ## The star of `d` -/

def m3 (a : ℕ) (S : Finset (Fin 3)) (e : En) : Bool := !e.s && Nat.beq e.c (cdS S) && Nat.beq e.t (kind (lab a) S)
theorem chk3 : ((List.range 52).all fun a =>
    pw (m3 a) (subs3.filter fun S => ∀ i ∈ S, ∀ j ∈ S, lab a (zz i) = lab a (zz j) → i = j) (yR.getD a [])) = true := by decide +kernel
theorem py_cl {R : Type*} [CommRing R] (y : Fin 3 → R) (a : ℕ) (ha : a < 52) (k : Fin 5) : Formulas.py y a k = cl y k (lab a) := by
  have h := List.all_eq_true.mp chk3 a (List.mem_range.mpr ha)
  rw [cl, sum_subs3]
  simp only [ite_and]
  rw [sum_filter_list]
  refine (pw_sum _ _ _ (fun S e he => ?_) _ _ h).symm
  simp only [m3, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at he
  rw [En.val_eq, he.1.1, he.1.2, mon_cdS3, he.2]
  by_cases hk : kind (lab a) S = k
  · simp [sg, hk]
  · have : ¬ ((kind (lab a) S : ℕ) = k) := fun e => hk (Fin.ext e)
    simp [hk, this]

end CoverFour.Automaton
