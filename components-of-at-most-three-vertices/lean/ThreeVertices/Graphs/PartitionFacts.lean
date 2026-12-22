import ThreeVertices.Defs

/-!
# Finite facts about the 15 partitions of four points, checked by the kernel

`Classical` is not opened here, so that the `Decidable` instances compute.
-/

open KGW

namespace Three
namespace GraphAux

/-- Bit `16 k + 4 i + j`: terminals `i`, `j` lie in one block of the partition number `k`. -/
def CN : ℕ := 911941693563835460185258744656492636305633614552855186728381371418935295
/-- Bit `15 a + b`: partitions `a` and `b` join without a cycle. -/
def OKN : ℕ := 53919454181096280805944846580186000401304133803417742244552315518976

def cn (k : Fin 15) (i j : Fin 4) : Bool := Nat.testBit CN (16 * k.val + 4 * i.val + j.val)
def ok (a b : Fin 15) : Bool := Nat.testBit OKN (15 * a.val + b.val)
def or2 (a b : Fin 15) (i j : Fin 4) : Bool := cn a i j || cn b i j
/-- Join of two partitions: chains of three steps suffice on four points. -/
def jn (a b : Fin 15) (i j : Fin 4) : Bool :=
  (List.finRange 4).any fun x => (List.finRange 4).any fun y => or2 a b i x && or2 a b x y && or2 a b y j

theorem cn_refl : ∀ k i, cn k i i = true := by decide +kernel
theorem cn_symm : ∀ k i j, cn k i j = cn k j i := by decide +kernel
theorem cn_uniq : ∀ k l, (∀ i j, cn k i j = cn l i j) → k = l := by decide +kernel
theorem jn_left : ∀ a b i j, cn a i j = true → jn a b i j = true := by decide +kernel
theorem jn_right : ∀ a b i j, cn b i j = true → jn a b i j = true := by decide +kernel
theorem jn_refl : ∀ a b i, jn a b i i = true := by decide +kernel
theorem jn_symm : ∀ a b i j, jn a b i j = true → jn a b j i = true := by decide +kernel
theorem jn_trans : ∀ a b i j k, jn a b i j = true → jn a b j k = true → jn a b i k = true := by
  decide +kernel
theorem ok_empty : ∀ b, ok 14 b = true := by decide +kernel
theorem cn_14 : ∀ i j, cn 14 i j = true ↔ i = j := by decide +kernel

/-- Three points: connectivity is transitive in every order. -/
def tri (x y z : Bool) : Bool := (!(x && y) || z) && (!(x && z) || y) && (!(y && z) || x)

def isC (b01 b02 b03 b12 b13 b23 : Bool) (k : Fin 15) : Bool :=
  (cn k 0 1 == b01) && (cn k 0 2 == b02) && (cn k 0 3 == b03) && (cn k 1 2 == b12) && (cn k 1 3 == b13) &&
    (cn k 2 3 == b23)

def exC (b01 b02 b03 b12 b13 b23 : Bool) : Bool :=
  !(tri b01 b12 b02 && tri b01 b13 b03 && tri b02 b23 b03 && tri b12 b23 b13) ||
    (List.finRange 15).any (isC b01 b02 b03 b12 b13 b23)

theorem exC_true : ∀ b01 b02 b03 b12 b13 b23 : Bool, exC b01 b02 b03 b12 b13 b23 = true := by
  decide +kernel

theorem ex_cls (b01 b02 b03 b12 b13 b23 : Bool) (h1 : tri b01 b12 b02 = true) (h2 : tri b01 b13 b03 = true)
    (h3 : tri b02 b23 b03 = true) (h4 : tri b12 b23 b13 = true) :
    ∃ k, cn k 0 1 = b01 ∧ cn k 0 2 = b02 ∧ cn k 0 3 = b03 ∧ cn k 1 2 = b12 ∧ cn k 1 3 = b13 ∧
      cn k 2 3 = b23 := by
  have h := exC_true b01 b02 b03 b12 b13 b23
  simp only [exC, h1, h2, h3, h4, Bool.and_self, Bool.not_true, Bool.false_or, List.any_eq_true] at h
  obtain ⟨k, _, hk⟩ := h
  simp only [isC, Bool.and_eq_true, beq_iff_eq] at hk
  exact ⟨k, hk.1.1.1.1.1, hk.1.1.1.1.2, hk.1.1.1.2, hk.1.1.2, hk.1.2, hk.2⟩

theorem jn_elim (a b : Fin 15) (i j : Fin 4) (h : jn a b i j = true) : ∃ x y,
    or2 a b i x = true ∧ or2 a b x y = true ∧ or2 a b y j = true := by
  simp only [jn, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨x, _, y, _, ⟨h1, h2⟩, h3⟩ := h
  exact ⟨x, y, h1, h2, h3⟩

/-- The partition `k` with the blocks of `a` and `b` united. -/
def mg (k : Fin 15) (a b i j : Fin 4) : Bool :=
  cn k i j || (cn k i a && cn k b j) || (cn k i b && cn k a j)

theorem ok_step : ∀ k a b l, (∀ i j, cn l i j = mg k a b i j) → cn k a b = false →
    ∀ k2, ok l k2 = (ok k k2 && !jn k k2 a b) := by decide +kernel

/-- Coefficient of `x a * y b` in entry `k` of the product. -/
def cf (k a b : Fin 15) : Bool := ok a b && decide (∀ i j, jn a b i j = cn k i j)

theorem cf_count : ∀ k a b : Fin 15, (mulList.filter (fun t => t.2.2 = k.val)).countP
    (fun t => t.1 % 15 = a.val ∧ t.2.1 % 15 = b.val) = if cf k a b then 1 else 0 := by decide +kernel

/-- Partition number of the single edge `i j`. -/
def ei (i j : Fin 4) : Fin 15 :=
  if i = j then 14 else if cn 4 i j then 4 else if cn 7 i j then 7 else if cn 11 i j then 11
  else if cn 10 i j then 10 else if cn 12 i j then 12 else 13

theorem ei_spec : ∀ a b i j, cn (ei a b) i j = mg 14 a b i j := by decide +kernel

/-- Partition numbers of the pairs 01, 02, 03, 12, 13, 23. -/
def ep : Fin 6 → Fin 15 := ![4, 7, 11, 10, 12, 13]

theorem ei_ep : ∀ i j, i ≠ j → ∃ p, ei i j = ep p := by decide +kernel

theorem cf_iff (k a b : Fin 15) : cf k a b = true ↔ ok a b = true ∧ ∀ i j, jn a b i j = cn k i j := by
  simp only [cf, Bool.and_eq_true, decide_eq_true_eq]

/-- The pairs of terminals of each partition, in the numbering of `Full.bitsF`. -/
def st : Fin 15 → Finset (Fin 6) :=
  ![{0,1,2,3,4,5}, {0,2,4}, {0,3,5}, {0,1}, {0}, {1,2,3}, {2,5}, {2}, {3,4}, {1,4,5}, {4}, {3}, {5}, {1}, ∅]

theorem st_spec : ∀ k, (0 ∈ st k ↔ cn k 0 1 = true) ∧ (1 ∈ st k ↔ cn k 2 3 = true) ∧
    (2 ∈ st k ↔ cn k 0 2 = true) ∧ (3 ∈ st k ↔ cn k 0 3 = true) ∧ (4 ∈ st k ↔ cn k 1 2 = true) ∧
    (5 ∈ st k ↔ cn k 1 3 = true) := by decide +kernel

theorem sum_list (x y : Tab) (l : List (ℕ × ℕ × ℕ)) :
    (l.map (fun t => at15 x t.1 * at15 y t.2.1)).sum =
      ∑ a : Fin 15, ∑ b : Fin 15, ((l.countP (fun t => t.1 % 15 = a.val ∧ t.2.1 % 15 = b.val) : ℕ) : ℝ) *
        (x a * y b) := by
  induction l with
  | nil => simp
  | cons c l ih =>
    have e : at15 x c.1 * at15 y c.2.1 = ∑ a : Fin 15, ∑ b : Fin 15,
        (if c.1 % 15 = a.val ∧ c.2.1 % 15 = b.val then (1 : ℝ) else 0) * (x a * y b) := by
      rw [Fintype.sum_eq_single (⟨c.1 % 15, Nat.mod_lt _ (by decide)⟩ : Fin 15),
        Fintype.sum_eq_single (⟨c.2.1 % 15, Nat.mod_lt _ (by decide)⟩ : Fin 15)]
      · simp [at15]
      · intro b hb
        rw [if_neg, zero_mul]
        rintro ⟨_, h⟩; exact hb (Fin.ext h.symm)
      · intro a ha
        apply Finset.sum_eq_zero; intro b _
        rw [if_neg, zero_mul]
        rintro ⟨h, _⟩; exact ha (Fin.ext h.symm)
    rw [List.map_cons, List.sum_cons, ih, e, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [List.countP_cons]
    by_cases h : c.1 % 15 = a.val ∧ c.2.1 % 15 = b.val
    · simp only [h, and_self, if_true, decide_true]; push_cast; ring
    · simp only [h, if_false, decide_false, Bool.false_eq_true]; push_cast; ring

/-- The product of tables as a sum over all pairs of partitions. -/
theorem tmul_eq_sum (x y : Tab) (k : Fin 15) :
    tmul x y k = ∑ a : Fin 15, ∑ b : Fin 15, if cf k a b = true then x a * y b else 0 := by
  unfold tmul
  rw [sum_list]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [cf_count k a b]
  by_cases h : cf k a b = true <;> simp [h]

/-- A single terminal edge added to the unit table. -/
theorem ad_single (p : Fin 6) (c : ℝ) (k : Fin 15) :
    ad (fun q => if q = p then c else 0) one k = (if k = 14 then 1 else 0) + c * (if k = ep p then 1 else 0) := by
  fin_cases p <;> fin_cases k <;>
    simp [ad, KGW.PS.edAll, KGW.PS.ed0, KGW.PS.ed1, KGW.PS.ed2, KGW.PS.ed3, KGW.PS.ed4, KGW.PS.ed5, one, ep]

end GraphAux
end Three
