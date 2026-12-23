import CoverFour.Automaton.NumbersToValues

/-!
# The machine computes the operator

Every matrix of the machine is related entry by entry to the functional it stands for.
-/

open Finset

namespace CoverFour.Automaton
open En

/-! ## Conditions on tables, decided once for each automaton -/

def tgt (T : Tb) (n : ℕ) : Bool := T.all (·.all fun e => Nat.blt e.t n)
def dgs (T : Tb) (t : ℕ) : Bool := T.all (·.all fun e => Nat.blt e.c 243 && Nat.ble (e.c % 3) t && Nat.ble (e.c / 3 % 3) t &&
  Nat.ble (e.c / 9 % 3) t && Nat.ble (e.c / 27 % 3) t && Nat.ble (e.c / 81 % 3) t)
/-- Longest row. -/
def mxl (T : Tb) : ℕ := T.foldr (fun r m => max r.length m) 0
def okB (B : Blk) : Bool := tgt B.A B.hgt && tgt B.B B.wid && ((dgs B.A 1 && dgs B.B 1) || (dgs B.A 2 && dgs B.B 0))
/-- Bound for the sum of the absolute values of the coefficients in one row of the operator. -/
def capB (B : Blk) : ℕ := mxl B.A * mxl B.B
def cap (bl : List (List Blk)) : ℕ := bl.foldr (fun l m => max ((l.map capB).sum) m) 0

theorem getD_mem_or {α : Type} (l : List α) (n : ℕ) (d : α) : l.getD n d ∈ l ∨ l.getD n d = d := by
  by_cases h : n < l.length
  · left; rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
  · right; exact List.getD_eq_default _ _ (not_lt.mp h)

theorem row_prop {T : Tb} {p : En → Prop} (h : ∀ r ∈ T, ∀ e ∈ r, p e) (a : ℕ) : ∀ e ∈ T.getD a [], p e := by
  rcases getD_mem_or T a [] with h' | h'
  · exact h _ h'
  · rw [h']; simp
theorem tgt_row {T : Tb} {n : ℕ} (h : tgt T n = true) (a : ℕ) : ∀ e ∈ T.getD a [], e.t < n :=
  row_prop (fun r hr e he => by simpa [tgt] using List.all_eq_true.mp (List.all_eq_true.mp h r hr) e he) a
theorem dgs_row {T : Tb} {t : ℕ} (h : dgs T t = true) (a : ℕ) : ∀ e ∈ T.getD a [], e.c < 243 ∧ ∀ i, dg e.c i ≤ t :=
  row_prop (fun r hr e he => by
    have := List.all_eq_true.mp (List.all_eq_true.mp h r hr) e he
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at this
    obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := this
    refine ⟨h0, fun i => ?_⟩
    fin_cases i <;> simpa [dg] using by assumption) a
theorem le_mxl (T : Tb) (a : ℕ) : (T.getD a []).length ≤ mxl T := by
  rcases getD_mem_or T a [] with h | h
  · generalize T.getD a [] = r at h
    induction T with
    | nil => simp at h
    | cons s T ih =>
      rcases List.mem_cons.mp h with rfl | h
      · exact le_max_left _ _
      · exact (ih h).trans (le_max_right _ _)
  · rw [h]; simp

/-! ## Entries of the results of list operations -/

theorem zadd_get (l m : List Num) (j : ℕ) : (zadd l m).getD j .z = ladd (l.getD j .z) (m.getD j .z) := by
  induction l generalizing m j with
  | nil => simp [zadd, z_ladd]
  | cons a l ih =>
    cases m with
    | nil =>
      change (a :: zadd l []).getD j .z = _
      cases j with
      | zero => simp [ladd_z]
      | succ j => simpa using ih [] j
    | cons b m =>
      change (ladd a b :: zadd l m).getD j .z = _
      cases j with
      | zero => simp
      | succ j => simpa using ih m j
theorem madd_get (l m : Mat Num) (i j : ℕ) :
    ((madd l m).getD i []).getD j .z = ladd ((l.getD i []).getD j .z) ((m.getD i []).getD j .z) := by
  induction l generalizing m i with
  | nil => simp [madd, z_ladd]
  | cons a l ih =>
    cases m with
    | nil =>
      change ((a :: madd l []).getD i []).getD j .z = _
      cases i with
      | zero => simp [ladd_z]
      | succ i => simpa using ih [] i
    | cons b m =>
      change ((zadd a b :: madd l m).getD i []).getD j .z = _
      cases i with
      | zero => simpa only [List.getD_cons_zero] using zadd_get a b j
      | succ i => simpa using ih m i
theorem mp_get {α β : Type} (f : α → β) (l : List α) (n : ℕ) (d : α) (d' : β) (h : f d = d') : (mp f l).getD n d' = f (l.getD n d) := by
  rw [mp_eq, ← h, List.getD_map]
theorem term_get (w : ℕ) (M : Mat Num) (e : En) (j : ℕ) : (term w M e).getD j .z =
    En.rec (fun c _ => lshl (w * c) ((M.getD e.t []).getD j .z)) (fun c _ => lneg (w * c) ((M.getD e.t []).getD j .z)) e := by
  cases e with
  | e0 c t => simp only [term, nth_eq]; exact mp_get _ _ _ _ _ rfl
  | e1 c t => simp only [term, nth_eq]; exact mp_get _ _ _ _ _ rfl
theorem hd_eq (l : List Num) : hd l = l.getD 0 .z := by cases l <;> rfl
theorem tl_eq (l : List Num) (j : ℕ) : (tl l).getD j .z = l.getD (j + 1) .z := by cases l <;> simp [tl]
theorem tr_get (n : ℕ) (M : Mat Num) (i j : ℕ) (hj : j < n) : ((tr n M).getD j []).getD i .z = (M.getD i []).getD j .z := by
  induction n generalizing M j with
  | zero => omega
  | succ n ih =>
    change ((mp hd M :: tr n (mp tl M)).getD j []).getD i .z = _
    cases j with
    | zero => simp only [List.getD_cons_zero]; rw [mp_get hd M i [] .z rfl, hd_eq]
    | succ j => simp only [List.getD_cons_succ]; rw [ih _ _ (by omega), mp_get tl M i [] [] rfl, tl_eq]

variable {R : Type*} [CommRing R] {bits g : ℕ} {x : Fin 5 → R} {P : ℕ → R}

theorem side_rel {T : Tb} {t t' b : ℕ} (hT : dgs T t' = true) (M : Mat Num) (Φ : ℕ → R) (j a : ℕ)
    (h : ∀ e ∈ T.getD a [], Rel bits g x P t b ((M.getD e.t []).getD j .z) (Φ e.t)) :
    Rel bits g x P (t + t') (mxl T * b) (((side (bits * g) T M).getD a []).getD j .z) (sum1 x T a Φ) := by
  have h1 : (side (bits * g) T M).getD a [] = (T.getD a []).foldr (fun e acc => zadd (term (bits * g) M e) acc) [] := by
    rw [side, mp_get _ T a [] [] rfl, fld_eq]
  rw [h1, sum1]
  have h2 := dgs_row hT a
  refine Rel.mono (b := (T.getD a []).length * b) ?_ le_rfl (Nat.mul_le_mul_right _ (le_mxl T a))
  generalize T.getD a [] = r at h h2
  induction r with
  | nil => simpa using Rel.zero _ _
  | cons e r ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, List.length_cons, zadd_get, term_get]
    rw [show (r.length + 1) * b = b + r.length * b by ring]
    refine Rel.add ?_ (ih (fun e' he' => h e' (List.mem_cons_of_mem _ he')) fun e' he' => h2 e' (List.mem_cons_of_mem _ he'))
    exact (h e List.mem_cons_self).entry e (h2 e List.mem_cons_self).1 (h2 e List.mem_cons_self).2

/-- The matrices `D` stand for the functional `Φ`. -/
def Rels (bits g : ℕ) (x : Fin 5 → R) (P : ℕ → R) (t b : ℕ) (D : List (Mat Num)) (Φ : St R) : Prop :=
  ∀ L a c, Rel bits g x P t b (((D.getD L []).getD a []).getD c .z) (Φ L a c)

theorem blk_rel {B : Blk} (hB : okB B = true) {b : ℕ} {D : List (Mat Num)} {Φ : St R} (h : Rels bits g x P 0 b D Φ) (a c : ℕ) :
    Rel bits g x P 2 (capB B * b) (((blk (bits * g) D B).getD a []).getD c .z) (opB x B Φ a c) := by
  simp only [okB, Bool.and_eq_true, Bool.or_eq_true] at hB
  obtain ⟨⟨hA, hB'⟩, hd⟩ := hB
  have key : ∀ tA tB, dgs B.A tA = true → dgs B.B tB = true → tB + tA ≤ 2 →
      Rel bits g x P 2 (capB B * b) (((blk (bits * g) D B).getD a []).getD c .z) (opB x B Φ a c) := by
    intro tA tB h1 h2 h12
    have : capB B * b = mxl B.A * (mxl B.B * b) := by rw [capB, mul_assoc]
    rw [this, blk, opB, nth_eq]
    refine Rel.mono (t := 0 + tB + tA) (side_rel h1 _ (fun a' => sum1 x B.B c fun b' => Φ B.dst a' b') c a fun e he => ?_)
      (by omega) le_rfl
    rw [tr_get _ _ _ _ (tgt_row hA a e he)]
    refine side_rel h2 _ (fun b' => Φ B.dst e.t b') e.t c fun e' he' => ?_
    rw [tr_get _ _ _ _ (tgt_row hB' c e' he')]
    exact h _ _ _
  rcases hd with hd | hd
  · exact key 1 1 hd.1 hd.2 le_rfl
  · exact key 2 0 hd.1 hd.2 le_rfl

theorem step_rel {bl : List (List Blk)} (hbl : bl.all (·.all okB) = true) {b : ℕ} {D : List (Mat Num)} {Φ : St R}
    (h : Rels bits g x P 0 b D Φ) : Rels bits g x P 2 (cap bl * b) (step (bits * g) bl D) (op x bl Φ) := by
  intro L a c
  have h1 : (step (bits * g) bl D).getD L [] = (bl.getD L []).foldr (fun B acc => madd (blk (bits * g) D B) acc) [] := by
    rw [step, mp_get _ bl L [] [] rfl, fld_eq]
  rw [h1, op]
  have h2 : ∀ B ∈ bl.getD L [], okB B = true := by
    rcases getD_mem_or bl L [] with h' | h'
    · exact List.all_eq_true.mp (List.all_eq_true.mp hbl _ h')
    · rw [h']; simp
  have h3 : ((bl.getD L []).map capB).sum ≤ cap bl := by
    clear h1 h2 hbl
    rcases getD_mem_or bl L [] with h | h
    · generalize bl.getD L [] = r at h
      induction bl with
      | nil => simp at h
      | cons s T ih =>
        rcases List.mem_cons.mp h with rfl | h
        · exact le_max_left _ _
        · exact (ih h).trans (le_max_right _ _)
    · rw [h]; simp
  refine Rel.mono (b := ((bl.getD L []).map capB).sum * b) ?_ le_rfl (Nat.mul_le_mul_right _ h3)
  clear h1 h3
  generalize bl.getD L [] = r at h2
  induction r with
  | nil => simpa using Rel.zero _ _
  | cons B r ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, madd_get, add_mul]
    exact (blk_rel (h2 B List.mem_cons_self) h a c).add (ih fun B' h' => h2 B' (List.mem_cons_of_mem _ h'))

end CoverFour.Automaton
