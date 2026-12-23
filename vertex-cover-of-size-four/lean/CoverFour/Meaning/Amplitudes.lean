import CoverFour.Meaning.OrdinaryVertex

/-!
# The amplitudes `am0, am1, am2` at the partition `par[a]` as signed lists of monomials
-/

open Finset

set_option maxRecDepth 100000
namespace CoverFour.Automaton
open En

section
variable {R : Type*} [CommRing R]

/-- The monomial with code `c` in three variables. -/
def m3v (v : Fin 3 → R) (c : ℕ) : R := v 0 ^ dg c 0 * v 1 ^ dg c 1 * v 2 ^ dg c 2
/-- Value of a signed list of monomials in the weights `v` at `z₁, z₂, z₃`. -/
def evW (v : Fin 3 → R) (L : List (Bool × ℕ)) : R := (L.map fun q => sg q.1 * m3v v q.2).sum
theorem evW_append (v : Fin 3 → R) (L M : List (Bool × ℕ)) : evW v (L ++ M) = evW v L + evW v M := by simp [evW]
def ng (L : List (Bool × ℕ)) : List (Bool × ℕ) := L.map fun q => (!q.1, q.2)
theorem evW_ng (v : Fin 3 → R) (L : List (Bool × ℕ)) : evW v (ng L) = -evW v L := by
  induction L with
  | nil => simp [ng, evW]
  | cons q L ih =>
    simp only [evW, ng, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; obtain ⟨b, c⟩ := q; cases b <;> simp [sg] <;> ring

/-- `b k`: `z_{k+1}` may hang on the path; `d01, d02, d12`: different blocks. -/
def wlB (b0 b1 b2 d01 d02 d12 : Bool) : List (Bool × ℕ) :=
  (false, 0) :: ((if b0 then [(false, 1)] else []) ++ ((if b1 then [(false, 3)] else []) ++ ((if b2 then [(false, 9)] else []) ++
  ((if b0 && b1 && d01 then [(false, 4)] else []) ++ ((if b0 && b2 && d02 then [(false, 10)] else []) ++ ((if b1 && b2 && d12 then [(false, 12)] else []) ++
  (if b0 && b1 && b2 && d01 && d02 && d12 then [(false, 13)] else [])))))))

theorem prod_blocks (v : Fin 3 → R) (g : Fin 3 → Fin 5) (B : Finset (Fin 5)) :
    ∏ b ∈ B, (1 + ∑ k : Fin 3, if g k = b then v k else 0) =
      evW v (wlB (decide (g 0 ∈ B)) (decide (g 1 ∈ B)) (decide (g 2 ∈ B)) (decide (g 0 ≠ g 1)) (decide (g 0 ≠ g 2)) (decide (g 1 ≠ g 2))) := by
  have h : ∏ b ∈ B, (1 + ∑ k : Fin 3, if g k = b then v k else 0) =
      ∏ b ∈ ({g 0, g 1, g 2} : Finset (Fin 5)).filter (· ∈ B), (1 + ∑ k : Fin 3, if g k = b then v k else 0) := by
    symm
    refine prod_subset (fun b hb => (mem_filter.mp hb).2) fun b hb hn => ?_
    have : b ≠ g 0 ∧ b ≠ g 1 ∧ b ≠ g 2 := by
      refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact hn (by simp [hb])
    simp [Fin.sum_univ_three, this.1.symm, this.2.1.symm, this.2.2.symm]
  rw [h]
  simp only [Fin.sum_univ_three]
  generalize g 0 = p, g 1 = q, g 2 = r
  by_cases d01 : p = q
  · subst d01
    by_cases d12 : p = r
    · subst d12
      by_cases h0 : p ∈ B <;> simp [filter_singleton, h0, wlB, evW, m3v, dg, sg]
      ring
    · have d21 : r ≠ p := fun e => d12 e.symm
      by_cases h0 : p ∈ B <;> by_cases h2 : r ∈ B <;>
        simp [filter_insert, filter_singleton, h0, h2, d12, d21, wlB, evW, m3v, dg, sg] <;> ring
  · have d10 : q ≠ p := fun e => d01 e.symm
    by_cases d12 : q = r
    · subst d12
      by_cases h0 : p ∈ B <;> by_cases h2 : q ∈ B <;>
        simp [filter_insert, filter_singleton, h0, h2, d01, d10, wlB, evW, m3v, dg, sg] <;> ring
    · have d21 : r ≠ q := fun e => d12 e.symm
      by_cases d02 : p = r
      · subst d02
        by_cases h0 : p ∈ B <;> by_cases h2 : q ∈ B <;>
          simp [filter_insert, filter_singleton, h0, h2, d01, d10, wlB, evW, m3v, dg, sg] <;> ring
      · have d20 : r ≠ p := fun e => d02 e.symm
        by_cases h0 : p ∈ B <;> by_cases h1 : q ∈ B <;> by_cases h2 : r ∈ B <;>
          simp [filter_insert, filter_singleton, h0, h1, h2, d01, d10, d12, d21, d02, d20, wlB, evW, m3v, dg, sg] <;> ring

/-! ## The labels of `par[a]` as natural numbers -/

/-- Label of the terminal `i` in the partition `a`. -/
def la (a i : ℕ) : ℕ := (par.getD a []).getD i 0
theorem la_lt : ∀ a < 52, ∀ i : Fin 5, la a i < 5 := by
  have h : ((List.range 52).all fun a => ([0, 1, 2, 3, 4] : List (Fin 5)).all fun i => Nat.blt (la a i) 5) = true := by decide +kernel
  intro a ha i
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp h a (List.mem_range.mpr ha)) i (by fin_cases i <;> simp)
  simpa [Nat.blt_eq] using h1
theorem lab_val {a : ℕ} (ha : a < 52) (i : Fin 5) : (lab a i : ℕ) = la a i := Nat.mod_eq_of_lt (la_lt a ha i)
theorem lab_eq {a : ℕ} (ha : a < 52) (i j : Fin 5) : lab a i = lab a j ↔ Nat.beq (la a i) (la a j) = true := by
  rw [Nat.beq_eq, ← lab_val ha, ← lab_val ha, Fin.ext_iff]

/-- The monomials of `off O v (lab a)`, `O` a list of labels. -/
def wl (a : ℕ) (O : List ℕ) : List (Bool × ℕ) :=
  if O.any (Nat.beq (la a 4)) then [] else
    wlB (!O.any (Nat.beq (la a 1)) && !Nat.beq (la a 1) (la a 4)) (!O.any (Nat.beq (la a 2)) && !Nat.beq (la a 2) (la a 4))
      (!O.any (Nat.beq (la a 3)) && !Nat.beq (la a 3) (la a 4)) (!Nat.beq (la a 1) (la a 2)) (!Nat.beq (la a 1) (la a 3)) (!Nat.beq (la a 2) (la a 3))
theorem off_eq (v : Fin 3 → R) {a : ℕ} (ha : a < 52) (O : Finset (Fin 5)) (O' : List ℕ) (h : ∀ i : Fin 5, i ∈ O ↔ (i : ℕ) ∈ O') :
    off O v (lab a) = evW v (wl a O') := by
  have hm : ∀ i : Fin 5, O'.any (Nat.beq (la a i)) = decide (lab a i ∈ O) := fun i => by
    rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq, h, lab_val ha]
    constructor
    · rintro ⟨x, hx, e⟩; rw [Nat.beq_eq] at e; rwa [e]
    · exact fun hx => ⟨_, hx, by rw [Nat.beq_eq]⟩
  have hb : ∀ i j : Fin 5, Nat.beq (la a i) (la a j) = decide (lab a i = lab a j) := fun i j => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact (lab_eq ha i j).symm
  have a4 := hm 4; have a1 := hm 1; have a2 := hm 2; have a3 := hm 3
  have b14 := hb 1 4; have b24 := hb 2 4; have b34 := hb 3 4; have b12 := hb 1 2; have b13 := hb 1 3; have b23 := hb 2 3
  simp only [Fin.isValue, Fin.val_one, Fin.val_two, show ((4 : Fin 5) : ℕ) = 4 from rfl, show ((3 : Fin 5) : ℕ) = 3 from rfl,
    show ((1 : Fin 5) : ℕ) = 1 from rfl, show ((2 : Fin 5) : ℕ) = 2 from rfl] at a4 a1 a2 a3 b14 b24 b34 b12 b13 b23
  unfold off wl
  rw [a4]
  by_cases h4 : lab a 4 ∈ O
  · simp [h4, evW]
  · rw [ite_eq_right h4, decide_eq_false h4, ite_eq_right Bool.false_ne_true, prod_blocks v (fun k => lab a (zz k)), a1, a2, a3, b14, b24, b34, b12, b13, b23]
    have z0 : zz 0 = 1 := rfl
    have z1 : zz 1 = 2 := rfl
    have z2 : zz 2 = 3 := rfl
    congr 2 <;> simp [z0, z1, z2, and_comm]

/-- The lists of `am0`, `dir1`, `dir2`, `am1`, `am2`. -/
def L0 (a j : ℕ) : List (Bool × ℕ) := if Nat.beq (la a 0) (la a (j + 1)) then wl a [la a 0] else []
def D1 (a j p q : ℕ) : List (Bool × ℕ) :=
  if Nat.beq (la a 0) (la a p) && (Nat.beq (la a q) (la a (j + 1)) && !Nat.beq (la a p) (la a q)) then wl a [la a p, la a q] else []
def D2 (a j p q p' q' : ℕ) : List (Bool × ℕ) :=
  if Nat.beq (la a 0) (la a p) && (Nat.beq (la a q) (la a p') && (Nat.beq (la a q') (la a (j + 1)) &&
    (!Nat.beq (la a p) (la a q) && (!Nat.beq (la a p') (la a q') && !Nat.beq (la a p) (la a q'))))) then wl a [la a p, la a q, la a q'] else []
def L1 (a j p q : ℕ) : List (Bool × ℕ) := D1 a j p q ++ ng (D1 a j q p)
def L2 (a j p q p' q' : ℕ) : List (Bool × ℕ) :=
  (D2 a j p q p' q' ++ (ng (D2 a j q p p' q') ++ (ng (D2 a j p q q' p') ++ D2 a j q p q' p')))
    ++ ng (D2 a j p' q' p q ++ (ng (D2 a j q' p' p q) ++ (ng (D2 a j p' q' q p) ++ D2 a j q' p' q p)))

theorem am0_eq (v : Fin 3 → R) {a : ℕ} (ha : a < 52) (j : Fin 3) : am0 v j (lab a) = evW v (L0 a j) := by
  have h := lab_eq ha 0 (zz j)
  rw [am0, L0, show (la a ((j : ℕ) + 1)) = la a (zz j : Fin 5) from rfl, show la a 0 = la a (0 : Fin 5) from rfl]
  by_cases h1 : lab a 0 = lab a (zz j)
  · rw [ite_eq_left h1, ite_eq_left (h.mp h1)]
    exact off_eq v ha _ _ fun i => by simp [Fin.ext_iff, lab_val ha]
  · rw [ite_eq_right h1, ite_eq_right fun e => h1 (h.mpr e)]; simp [evW]
theorem dir1_eq (v : Fin 3 → R) {a : ℕ} (ha : a < 52) (j : Fin 3) (p q : Fin 4) : dir1 v j p q (lab a) = evW v (D1 a j p q) := by
  have h1 := lab_eq ha 0 p.castSucc
  have h2 := lab_eq ha q.castSucc (zz j)
  have h3 := lab_eq ha p.castSucc q.castSucc
  rw [dir1, D1, show (la a ((j : ℕ) + 1)) = la a (zz j : Fin 5) from rfl, show la a 0 = la a (0 : Fin 5) from rfl,
    show la a p = la a (p.castSucc : Fin 5) from rfl, show la a q = la a (q.castSucc : Fin 5) from rfl]
  have hc : (lab a 0 = lab a p.castSucc ∧ lab a q.castSucc = lab a (zz j) ∧ lab a p.castSucc ≠ lab a q.castSucc) ↔
      (Nat.beq (la a (0 : Fin 5)) (la a (p.castSucc : Fin 5)) && (Nat.beq (la a (q.castSucc : Fin 5)) (la a (zz j : Fin 5)) &&
        !Nat.beq (la a (p.castSucc : Fin 5)) (la a (q.castSucc : Fin 5)))) = true := by
    simp only [Bool.and_eq_true, Bool.not_eq_true', ← h1, ← h2, ne_eq, h3, Bool.not_eq_true]
  by_cases h : lab a 0 = lab a p.castSucc ∧ lab a q.castSucc = lab a (zz j) ∧ lab a p.castSucc ≠ lab a q.castSucc
  · rw [ite_eq_left h, ite_eq_left (hc.mp h)]
    exact off_eq v ha _ _ fun i => by simp [Fin.ext_iff, lab_val ha]
  · rw [ite_eq_right h, ite_eq_right fun e => h (hc.mpr e)]; simp [evW]
theorem dir2_eq (v : Fin 3 → R) {a : ℕ} (ha : a < 52) (j : Fin 3) (p q p' q' : Fin 4) :
    dir2 v j p q p' q' (lab a) = evW v (D2 a j p q p' q') := by
  have h1 := lab_eq ha 0 p.castSucc
  have h2 := lab_eq ha q.castSucc p'.castSucc
  have h3 := lab_eq ha q'.castSucc (zz j)
  have h4 := lab_eq ha p.castSucc q.castSucc
  have h5 := lab_eq ha p'.castSucc q'.castSucc
  have h6 := lab_eq ha p.castSucc q'.castSucc
  rw [dir2, D2, show (la a ((j : ℕ) + 1)) = la a (zz j : Fin 5) from rfl, show la a 0 = la a (0 : Fin 5) from rfl,
    show la a p = la a (p.castSucc : Fin 5) from rfl, show la a q = la a (q.castSucc : Fin 5) from rfl,
    show la a p' = la a (p'.castSucc : Fin 5) from rfl, show la a q' = la a (q'.castSucc : Fin 5) from rfl]
  have hc : (lab a 0 = lab a p.castSucc ∧ lab a q.castSucc = lab a p'.castSucc ∧ lab a q'.castSucc = lab a (zz j) ∧
      lab a p.castSucc ≠ lab a q.castSucc ∧ lab a p'.castSucc ≠ lab a q'.castSucc ∧ lab a p.castSucc ≠ lab a q'.castSucc) ↔
      (Nat.beq (la a (0 : Fin 5)) (la a (p.castSucc : Fin 5)) && (Nat.beq (la a (q.castSucc : Fin 5)) (la a (p'.castSucc : Fin 5)) &&
        (Nat.beq (la a (q'.castSucc : Fin 5)) (la a (zz j : Fin 5)) && (!Nat.beq (la a (p.castSucc : Fin 5)) (la a (q.castSucc : Fin 5)) &&
        (!Nat.beq (la a (p'.castSucc : Fin 5)) (la a (q'.castSucc : Fin 5)) &&
          !Nat.beq (la a (p.castSucc : Fin 5)) (la a (q'.castSucc : Fin 5))))))) = true := by
    simp only [Bool.and_eq_true, Bool.not_eq_true', ← h1, ← h2, ← h3, ne_eq, h4, h5, h6, Bool.not_eq_true]
  by_cases h : lab a 0 = lab a p.castSucc ∧ lab a q.castSucc = lab a p'.castSucc ∧ lab a q'.castSucc = lab a (zz j) ∧
      lab a p.castSucc ≠ lab a q.castSucc ∧ lab a p'.castSucc ≠ lab a q'.castSucc ∧ lab a p.castSucc ≠ lab a q'.castSucc
  · rw [ite_eq_left h, ite_eq_left (hc.mp h)]
    exact off_eq v ha _ _ fun i => by simp [Fin.ext_iff, lab_val ha]
  · rw [ite_eq_right h, ite_eq_right fun e => h (hc.mpr e)]; simp [evW]
theorem am1_eq (v : Fin 3 → R) {a : ℕ} (ha : a < 52) (j : Fin 3) (p q : Fin 4) : am1 v j p q (lab a) = evW v (L1 a j p q) := by
  rw [am1, L1, evW_append, evW_ng, dir1_eq v ha, dir1_eq v ha]; ring
theorem am2_eq (v : Fin 3 → R) {a : ℕ} (ha : a < 52) (j : Fin 3) (p q p' q' : Fin 4) :
    am2 v j p q p' q' (lab a) = evW v (L2 a j p q p' q') := by
  rw [am2, L2]
  simp only [evW_append, evW_ng, dir2_eq v ha]; ring

end
end CoverFour.Automaton
