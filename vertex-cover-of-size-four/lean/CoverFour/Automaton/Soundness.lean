import CoverFour.Automaton.MachineOperator

/-!
# Soundness of the certificate

`cert_sound`: if the kernel checks succeed for the empty list and for all groups of pivots, then the functional of every list of
outside vertices has the form `fillR ru P'`; so it vanishes on the start pair, whose rule is empty.
-/

open Finset

namespace CoverFour.Automaton
open En

/-- Largest sum of absolute values of coefficients in a rule. -/
def absR (r : List ℕ) : ℕ := (r.map fun c => ((((c % 1024 : ℕ) : ℤ) - 512).natAbs)).sum
def capM (l : Mat (List ℕ)) : ℕ := l.foldr (fun r m => max (r.foldr (fun r m => max (absR r) m) 0) m) 0
def capR (ru : Rules) : ℕ := ru.foldr (fun r m => max (capM r) m) 0
def absP (q : List (ℕ × ℕ × ℕ × ℕ)) : ℕ := (q.map fun c => ((c.1 : ℤ) - 512).natAbs).sum
def capP (pv : Pick) : ℕ := pv.foldr (fun r m => max (absP r) m) 0

theorem le_foldr_max {α : Type} (f : α → ℕ) (l : List α) (d : α) (hd : f d = 0) (n : ℕ) :
    f (l.getD n d) ≤ l.foldr (fun r m => max (f r) m) 0 := by
  induction l generalizing n with
  | nil => simp [hd]
  | cons a l ih => cases n with
    | zero => simp
    | succ n => simpa using Or.inr (ih n)

theorem absR_le (ru : Rules) (L a c : ℕ) : absR (((ru.getD L []).getD a []).getD c []) ≤ capR ru :=
  ((le_foldr_max absR ((ru.getD L []).getD a []) [] rfl c).trans
    (le_foldr_max (fun r : List (List ℕ) => r.foldr (fun r m => max (absR r) m) 0) (ru.getD L []) [] rfl a)).trans
    (le_foldr_max capM ru [] rfl L)

variable {R : Type*} [CommRing R] {bits g : ℕ} {x : Fin 5 → R} {P : ℕ → R}

theorem comb_rel {t b : ℕ} (C : Mat Num) (P' : ℕ → R) (h : ∀ k, Rel bits g x P t b (at2 C k) (P' k)) (r : List ℕ) :
    Rel bits g x P t (absR r * b) (comb C r) (comR P' r) := by
  rw [comb, fld_eq, comR, absR]
  induction r with
  | nil => simpa using Rel.zero _ _
  | cons c r ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, add_mul]
    exact ((h (c / 1024)).smul (c % 1024)).add ih

theorem fill_get (ru : Rules) (C : Mat Num) (L a c : ℕ) :
    (((fill ru C).getD L []).getD a []).getD c .z = comb C (((ru.getD L []).getD a []).getD c []) := by
  rw [fill, mp_get _ ru L [] [] rfl, mp_get _ _ a [] [] rfl, mp_get _ _ c [] Num.z rfl]

theorem fill_rel {t b : ℕ} (ru : Rules) (C : Mat Num) (P' : ℕ → R) (h : ∀ k, Rel bits g x P t b (at2 C k) (P' k)) :
    Rels bits g x P t (capR ru * b) (fill ru C) (fillR ru P') := by
  intro L a c
  rw [fill_get]
  exact (comb_rel C P' h _).mono le_rfl (Nat.mul_le_mul_right _ (absR_le ru L a c))

/-- The pivot values of one group. -/
def grp (k0 g : ℕ) (P : ℕ → R) : ℕ → R := fun k => if k0 ≤ k ∧ k < k0 + g then P k else 0

theorem unit_rel (bits g : ℕ) (x : Fin 5 → R) (P : ℕ → R) {j : ℕ} (hj : j < g) :
    Rel bits g x P 0 1 (.p (Nat.shiftLeft 1 (bits * j)) 0) (P j) := by
  classical
  refine ⟨Finsupp.single (0, j) 1, fun q hq => ?_, fun q => ?_, ?_, ?_⟩
  · have : q = (0, j) := by simpa using Finsupp.support_single_subset hq
    subst this; exact ⟨fun i => le_rfl, hj⟩
  · rw [Finsupp.single_apply]; split_ifs <;> simp
  · simp [NF, cd, Nat.shiftLeft_eq]
  · simp [RF]

theorem combU_rel (k0 : ℕ) (P : ℕ → R) (r : List ℕ) :
    Rel bits g x (fun j => P (k0 + j)) 0 (absR r) (combU (1024 * k0) (1024 * (k0 + g)) bits k0 r) (comR (grp k0 g P) r) := by
  rw [combU, fld_eq, comR, absR]
  induction r with
  | nil => simpa using Rel.zero _ _
  | cons c r ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    by_cases h1 : k0 ≤ c / 1024 ∧ c / 1024 < k0 + g
    · have e1 : Nat.ble (1024 * k0) c = true := by rw [Nat.ble_eq]; omega
      have e2 : Nat.ble (1024 * (k0 + g)) c = false := by rw [← Bool.not_eq_true, Nat.ble_eq]; omega
      rw [e1, e2, grp, ite_eq_left h1]
      simp only [Bool.cond_true, Bool.cond_false]
      refine Rel.add ?_ ih
      have := (unit_rel bits g x (fun j => P (k0 + j)) (j := c / 1024 - k0) (by omega)).smul (c % 1024)
      rw [mul_one] at this
      rw [show k0 + (c / 1024 - k0) = c / 1024 by omega] at this
      exact this
    · have e : (bif Nat.ble (1024 * k0) c then bif Nat.ble (1024 * (k0 + g)) c then
          r.foldr (fun c acc => bif Nat.ble (1024 * k0) c then bif Nat.ble (1024 * (k0 + g)) c then acc else
            ladd (lsm (Nat.mod c 1024) (.p (Nat.shiftLeft 1 (Nat.mul bits (Nat.sub (Nat.div c 1024) k0))) 0)) acc else acc) .z
          else ladd (lsm (Nat.mod c 1024) (.p (Nat.shiftLeft 1 (Nat.mul bits (Nat.sub (Nat.div c 1024) k0))) 0))
            (r.foldr (fun c acc => bif Nat.ble (1024 * k0) c then bif Nat.ble (1024 * (k0 + g)) c then acc else
            ladd (lsm (Nat.mod c 1024) (.p (Nat.shiftLeft 1 (Nat.mul bits (Nat.sub (Nat.div c 1024) k0))) 0)) acc else acc) .z)
          else r.foldr (fun c acc => bif Nat.ble (1024 * k0) c then bif Nat.ble (1024 * (k0 + g)) c then acc else
            ladd (lsm (Nat.mod c 1024) (.p (Nat.shiftLeft 1 (Nat.mul bits (Nat.sub (Nat.div c 1024) k0))) 0)) acc else acc) .z)
          = r.foldr (fun c acc => bif Nat.ble (1024 * k0) c then bif Nat.ble (1024 * (k0 + g)) c then acc else
            ladd (lsm (Nat.mod c 1024) (.p (Nat.shiftLeft 1 (Nat.mul bits (Nat.sub (Nat.div c 1024) k0))) 0)) acc else acc) .z := by
        by_cases h2 : k0 ≤ c / 1024
        · have e1 : Nat.ble (1024 * k0) c = true := by rw [Nat.ble_eq]; omega
          have e2 : Nat.ble (1024 * (k0 + g)) c = true := by rw [Nat.ble_eq]; omega
          rw [e1, e2]; rfl
        · have e1 : Nat.ble (1024 * k0) c = false := by rw [← Bool.not_eq_true, Nat.ble_eq]; omega
          rw [e1]; rfl
      rw [e, grp, ite_eq_right h1, mul_zero, zero_add]
      exact ih.mono le_rfl (Nat.le_add_left _ _)

theorem fillU_rel (ru : Rules) (k0 : ℕ) (P : ℕ → R) :
    Rels bits g x (fun j => P (k0 + j)) 0 (capR ru) (fillU ru bits k0 g) (fillR ru (grp k0 g P)) := by
  intro L a c
  rw [fillU, mp_get _ ru L [] [] rfl, mp_get _ _ a [] [] rfl, mp_get _ _ c [] Num.z rfl]
  exact (combU_rel k0 P _).mono le_rfl (absR_le ru L a c)

/-- The pivot values of a functional. -/
def pickR (pv : Pick) (Φ : St R) (k : ℕ) : R :=
  ((pv.getD k []).map fun q => ((((q.1 : ℕ) : ℤ) - 512 : ℤ) : R) * Φ q.2.1 q.2.2.1 q.2.2.2).sum

theorem pick_rel {t b : ℕ} (pv : Pick) {D : List (Mat Num)} {Φ : St R} (h : Rels bits g x P t b D Φ) (k : ℕ) :
    Rel bits g x P t (capP pv * b) ((pick pv D).getD k .z) (pickR pv Φ k) := by
  rw [pick, mp_get _ pv k [] Num.z rfl, pickR]
  refine Rel.mono (b := absP (pv.getD k []) * b) ?_ le_rfl (Nat.mul_le_mul_right _ (le_foldr_max absP pv [] rfl k))
  rw [fld_eq, absP]
  generalize pv.getD k [] = r
  induction r with
  | nil => simpa using Rel.zero _ _
  | cons q r ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, add_mul, nth_eq]
    simp only [nth_eq] at ih
    exact ((h q.2.1 q.2.2.1 q.2.2.2).smul q.1).add ih

theorem chunk_get (f : ℕ) (l : List Num) (hl : l.length ≤ 32 * f) (k : ℕ) : at2 (chunk f l) k = l.getD k .z := by
  have key : ∀ (f : ℕ) (l : List Num), l.length ≤ 32 * f → ∀ i j, j < 32 →
      ((chunk f l).getD i []).getD j .z = l.getD (32 * i + j) .z := by
    intro f
    induction f with
    | zero => intro l hl i j _; have : l = [] := List.length_eq_zero_iff.mp (by omega); subst this; simp [chunk]
    | succ f ih =>
      intro l hl i j hj
      change ((l.take 32 :: chunk f (l.drop 32)).getD i []).getD j .z = _
      cases i with
      | zero => simp [List.getD_eq_getElem?_getD, List.getElem?_take, hj]
      | succ i =>
        simp only [List.getD_cons_succ]
        rw [ih (l.drop 32) (by simp; omega) i j hj]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
        congr 2; ring
  rw [at2, nth_eq, nth_eq]
  exact (key f l hl _ _ (Nat.mod_lt _ (by norm_num))).trans (by congr 1; exact Nat.div_add_mod k 32)

theorem eqR_get {l m : List Num} (h : eqR l m = true) (j : ℕ) : leq (l.getD j .z) (m.getD j .z) = true := by
  induction l generalizing m j with
  | nil =>
    induction m generalizing j with
    | nil => simp [leq]
    | cons b m ih =>
      change (leq .z b && eqR [] m) = true at h
      rw [Bool.and_eq_true] at h
      cases j with
      | zero => simpa using h.1
      | succ j => simpa using ih h.2 j
  | cons a l ih =>
    cases m with
    | nil =>
      change (leq a .z && eqR l []) = true at h
      rw [Bool.and_eq_true] at h
      cases j with
      | zero => simpa using h.1
      | succ j => simpa using ih h.2 j
    | cons b m =>
      change (leq a b && eqR l m) = true at h
      rw [Bool.and_eq_true] at h
      cases j with
      | zero => simpa using h.1
      | succ j => simpa using ih h.2 j
theorem eqM_get {l m : Mat Num} (h : eqM l m = true) (i : ℕ) : eqR (l.getD i []) (m.getD i []) = true := by
  induction l generalizing m i with
  | nil =>
    induction m generalizing i with
    | nil => simp [eqR]
    | cons b m ih =>
      change (eqR [] b && eqM [] m) = true at h
      rw [Bool.and_eq_true] at h
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i
  | cons a l ih =>
    cases m with
    | nil =>
      change (eqR a [] && eqM l []) = true at h
      rw [Bool.and_eq_true] at h
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i
    | cons b m =>
      change (eqR a b && eqM l m) = true at h
      rw [Bool.and_eq_true] at h
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i
theorem eqMs_get {l m : List (Mat Num)} (h : eqMs l m = true) (i : ℕ) : eqM (l.getD i []) (m.getD i []) = true := by
  induction l generalizing m i with
  | nil =>
    induction m generalizing i with
    | nil => simp [eqM]
    | cons b m ih =>
      change (eqM [] b && eqMs [] m) = true at h
      rw [Bool.and_eq_true] at h
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i
  | cons a l ih =>
    cases m with
    | nil =>
      change (eqM a [] && eqMs l []) = true at h
      rw [Bool.and_eq_true] at h
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i
    | cons b m =>
      change (eqM a b && eqMs l m) = true at h
      rw [Bool.and_eq_true] at h
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i

/-- One successful check: the operator maps the functional of `D` to one that satisfies the rules. -/
theorem chkD_sound {bl : List (List Blk)} (hbl : bl.all (·.all okB) = true) {ru : Rules} {pv : Pick} {D : List (Mat Num)}
    {Φ : St R} {b : ℕ} (hD : Rels bits g x P 0 b D Φ) (hpv : pv.length ≤ 1024)
    (hb : capR ru * (capP pv * (cap bl * b)) + cap bl * b < 2 ^ bits) (h : chkD bl ru pv (bits * g) D = true) :
    op x bl Φ = fillR ru (pickR pv (op x bl Φ)) := by
  have h1 := step_rel hbl hD
  have h2 := fill_rel ru (chunk 32 (pick pv (step (bits * g) bl D))) (pickR pv (op x bl Φ)) (fun k => by
    rw [chunk_get _ _ (by rw [pick, mp_eq, List.length_map]; omega)]; exact pick_rel pv h1 k)
  funext L a c
  exact ((h2 L a c).eq (h1 L a c) (eqR_get (eqM_get (eqMs_get h L) a) c) hb).symm

/-! ## Linearity and the main statement -/

theorem sum1_add (x : Fin 5 → R) (T : Tb) (a : ℕ) (f f' : ℕ → R) : sum1 x T a (fun j => f j + f' j) = sum1 x T a f + sum1 x T a f' := by
  simp only [sum1, mul_add, List.sum_map_add]
theorem op_add (x : Fin 5 → R) (bl : List (List Blk)) (D D' : St R) : op x bl (D + D') = op x bl D + op x bl D' := by
  funext L a b
  simp only [op, opB, Pi.add_apply, sum1_add, List.sum_map_add]
theorem fillR_add (ru : Rules) (P P' : ℕ → R) : fillR ru (P + P') = fillR ru P + fillR ru P' := by
  funext L a b
  simp only [fillR, comR, Pi.add_apply, mul_add, List.sum_map_add]
theorem fillR_zero (ru : Rules) : fillR ru (0 : ℕ → R) = 0 := by
  funext L a b
  simp [fillR, comR]
theorem op_zero (x : Fin 5 → R) (bl : List (List Blk)) : op x bl (0 : St R) = 0 := by
  have := op_add x bl (0 : St R) 0
  rw [add_zero] at this
  exact left_eq_add.mp this

/-- The conditions on an automaton and its data that do not depend on the group of pivots. -/
structure Good (bl : List (List Blk)) (ru : Rules) (pv : Pick) (bits K : ℕ) : Prop where
  blk : bl.all (·.all okB) = true
  len : pv.length ≤ 1024
  idx : ru.all (·.all (·.all (·.all fun c => Nat.blt c (1024 * K)))) = true
  bnd : capR ru * (capP pv * (cap bl * capR ru)) + cap bl * capR ru < 2 ^ bits
  start : ((ru.getD 0 []).getD 0 []).getD 0 [] = []

variable {bl : List (List Blk)} {ru : Rules} {pv : Pick} {K m : ℕ}

theorem fillR_cut (h : ru.all (·.all (·.all (·.all fun c => Nat.blt c (1024 * K)))) = true) (P : ℕ → R) :
    fillR ru P = fillR ru (grp 0 K P) := by
  funext L a b
  have hr : ∀ c ∈ ((ru.getD L []).getD a []).getD b [], c / 1024 < K := by
    intro c hc
    rcases getD_mem_or ((ru.getD L []).getD a []) b [] with h1 | h1
    · rcases getD_mem_or (ru.getD L []) a [] with h2 | h2
      · rcases getD_mem_or ru L [] with h3 | h3
        · have := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h _ h3) _ h2) _ h1) c hc
          rw [Nat.blt_eq] at this; omega
        · rw [h3] at h2; simp at h2
      · rw [h2] at h1; simp at h1
    · rw [h1] at hc; simp at hc
  simp only [fillR, comR]
  congr 1
  refine List.map_congr_left fun c hc => ?_
  rw [grp, ite_eq_left ⟨Nat.zero_le _, by simpa using hr c hc⟩]

theorem op_range (hG : Good bl ru pv bits K) (hK : K ≤ g * m) (h : ∀ i < m, chk bl ru pv bits (g * i) g = true) (x : Fin 5 → R)
    (P : ℕ → R) : ∃ P', op x bl (fillR ru P) = fillR ru P' := by
  have key : ∀ n ≤ m, ∃ P', op x bl (fillR ru (grp 0 (g * n) P)) = fillR ru P' := by
    intro n
    induction n with
    | zero =>
      intro _
      have : grp 0 (g * 0) P = 0 := by funext k; simp [grp]
      exact ⟨0, by rw [this, fillR_zero, op_zero]⟩
    | succ n ih =>
      intro hn
      obtain ⟨P1, h1⟩ := ih (by omega)
      have h2 := chkD_sound hG.blk (fillU_rel (bits := bits) (g := g) (x := x) ru (g * n) P) hG.len hG.bnd (h n (by omega))
      have : grp 0 (g * (n + 1)) P = grp 0 (g * n) P + grp (g * n) g P := by
        funext k
        simp only [grp, Pi.add_apply, Nat.zero_le, true_and, zero_add, mul_add, mul_one]
        by_cases a : k < g * n
        · simp [a, show k < g * n + g by omega, show ¬ g * n ≤ k by omega]
        · by_cases b : k < g * n + g <;> simp [a, b, show g * n ≤ k by omega]
      refine ⟨P1 + pickR pv (op x bl (fillR ru (grp (g * n) g P))), ?_⟩
      rw [fillR_add ru P1, ← h2, ← h1, ← op_add, ← fillR_add, this]
  rw [fillR_cut hG.idx]
  obtain ⟨P', h'⟩ := key m le_rfl
  refine ⟨P', ?_⟩
  rw [← h', fillR_cut hG.idx (grp 0 (g * m) P)]
  congr 2
  funext k
  by_cases a : k < K
  · simp [grp, a, show k < g * m by omega]
  · simp [grp, a]

theorem const_rel (x : Fin 5 → R) (u : Num) {b : ℕ} (h : u.v.natAbs ≤ b) : Rel bits 1 x (fun _ => 1) 0 b u ((u.v : ℤ) : R) := by
  classical
  refine ⟨Finsupp.single (0, 0) u.v, fun q hq => ?_, fun q => ?_, ?_, ?_⟩
  · have : q = (0, 0) := by simpa using Finsupp.support_single_subset hq
    subst this; exact ⟨fun i => le_rfl, one_pos⟩
  · rw [Finsupp.single_apply]; split_ifs
    · rw [Int.abs_eq_natAbs]; exact_mod_cast h
    · simp
  · simp [NF, cd]
  · simp [RF]

/-- **Soundness.** The functional of every list of outside vertices vanishes on the start pair. -/
theorem cert_sound {tm : List (Mat Num)} {b : ℕ} (hG : Good bl ru pv bits K) (hN : blN.all (·.all okB) = true)
    (hT : ∀ L a c, (((tm.getD L []).getD a []).getD c Num.z).v.natAbs ≤ b)
    (hb : capR ru * (capP pv * (cap blN * b)) + cap blN * b < 2 ^ bits) (h0 : chkD blN ru pv bits tm = true)
    (hK : K ≤ g * m) (h : ∀ i < m, chk bl ru pv bits (g * i) g = true) (y : Fin 3 → R) (l : List (Fin 5 → R)) :
    run bl (ini tm y) l 0 0 0 = 0 := by
  have key : ∃ P', run bl (ini tm y) l = fillR ru P' := by
    induction l with
    | nil =>
      refine ⟨_, chkD_sound (g := 1) (P := fun _ => 1) hN (fun L a c => const_rel _ _ (hT L a c)) hG.len hb ?_⟩
      rw [mul_one]; exact h0
    | cons x l ih =>
      obtain ⟨P1, h1⟩ := ih
      obtain ⟨P2, h2⟩ := op_range hG hK h x P1
      exact ⟨P2, by rw [← h2, ← h1]; rfl⟩
  obtain ⟨P', h'⟩ := key
  rw [h', fillR, hG.start]
  simp [comR]

end CoverFour.Automaton
