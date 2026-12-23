import CoverFour.Meaning.SignedSums
import CoverFour.Meaning.SpecialElements

/-!
# The run as a sum over the special vertices

`Sys` collects the recursion of `run` (the first copy sees the vertex `n z`, the second copy `z`) and the values on the empty list. `Sys.main`:
`V l 0 a b` is the sum over 0, 1, 2 special vertices of functionals of the partitions, plus the part with three special vertices.
-/

open Finset

namespace CoverFour.Automaton
open En

/-- The partition number `a`. -/
def lab (a : ℕ) : Lb := fun i => Fin.ofNat 5 ((par.getD a []).getD i 0)

section
variable {R : Type*} [CommRing R]

/-! ## `att` is linear -/

theorem att_add (x : Fin 5 → R) (F G : Lb → R) (l : Lb) : att x (fun μ => F μ + G μ) l = att x F l + att x G l := by
  simp only [att, ← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  split_ifs <;> ring
theorem att_zero (x : Fin 5 → R) (l : Lb) : att x (fun _ => (0 : R)) l = 0 := by simp [att]
theorem att_mul (x : Fin 5 → R) (c : R) (F : Lb → R) (l : Lb) : att x (fun μ => c * F μ) l = c * att x F l := by
  simp only [att, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  split_ifs <;> ring
theorem att_sum {ι : Type*} (x : Fin 5 → R) (s : Finset ι) (F : ι → Lb → R) (l : Lb) :
    att x (fun μ => ∑ i ∈ s, F i μ) l = ∑ i ∈ s, att x (F i) l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [att_zero]
  | insert i s hi ih => simp only [sum_insert hi, att_add, ih]

/-- An ordinary vertex on both copies. -/
def A2 (z z' : Fin 5 → R) : (Lb → Lb → R) →+ (Lb → Lb → R) where
  toFun Φ l l' := att z (fun μ => att z' (Φ μ) l') l
  map_zero' := by funext l l'; simp only [Pi.zero_apply]; simp [att]
  map_add' Φ Ψ := by
    funext l l'
    simp only [Pi.add_apply]
    rw [← att_add]; congr 1; funext μ
    exact att_add z' (Φ μ) (Ψ μ) l'
theorem A2_apply (z z' : Fin 5 → R) (Φ : Lb → Lb → R) (l l' : Lb) : A2 z z' Φ l l' = att z (fun μ => att z' (Φ μ) l') l := rfl

/-! ## Bilinear forms -/

def bil {p : ℕ} (c : Fin p → Fin p → R) (a b : Fin p → R) : R := ∑ i, ∑ j, c i j * (a i * b j)
def gyc (y : Fin 3 → R) (i j : Fin 3) : R := y i * y j + if i = j then y i else 0
theorem Gy_bil (y a b : Fin 3 → R) : Gy y a b = bil (gyc y) a b := by
  simp [Gy, bil, gyc, Fin.sum_univ_three]; ring
theorem o2_bil {p : ℕ} (c : Fin p → Fin p → R) (S T : Tb) (x x' : Fin 5 → R) (f g : ℕ → Fin p → R) (a b : ℕ) :
    o2 S T x x' (fun a b => bil c (f a) (g b)) a b = bil c (fun i => sum1 x S a fun t => f t i) (fun j => sum1 x' T b fun t => g t j) := by
  simp only [bil, o2, sum1_sum, sum1_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  congr 1
  simp only [mul_comm _ (sum1 x' T b fun t => g t j), sum1_mul]
theorem A2_bil {p : ℕ} (c : Fin p → Fin p → R) (z z' : Fin 5 → R) (f g : Lb → Fin p → R) (l l' : Lb) :
    A2 z z' (fun μ μ' => bil c (f μ) (g μ')) l l' = bil c (fun i => att z (fun μ => f μ i) l) (fun j => att z' (fun μ => g μ j) l') := by
  simp only [A2_apply, bil, att_sum, att_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  congr 1
  simp only [mul_comm _ (att z' (fun μ => g μ j) l'), att_mul]
theorem Bo_bil {p : ℕ} (c : Fin p → Fin p → R) (n : (Fin 5 → R) → Fin 5 → R) (L : List (Fin 5 → R)) (f g : Lb → Fin p → R) (l l' : Lb) :
    Bo (fun z => A2 (n z) z) L (fun μ μ' => bil c (f μ) (g μ')) l l' =
      bil c (fun i => (L.map n).foldr att (fun μ => f μ i) l) (fun j => L.foldr att (fun μ => g μ j) l') := by
  induction L generalizing l l' with
  | nil => rfl
  | cons z L ih =>
    have e : Bo (fun z => A2 (n z) z) L (fun μ μ' => bil c (f μ) (g μ')) =
      fun l l' => bil c (fun i => (L.map n).foldr att (fun μ => f μ i) l) (fun j => L.foldr att (fun μ => g μ j) l') := by
      funext l l'; exact ih l l'
    rw [Bo_cons, e, A2_bil]; rfl

/-! ## A special vertex on both copies -/

/-- From level 0 to level 1. -/
def P1 (x : Fin 5 → R) (D : ℕ → ℕ → R) (a b : ℕ) : R :=
  ((List.range 10).map fun k => mon x (cos.getD k 0) * o2 (sp0.getD k []) (sp0.getD k []) x x D a b).sum
/-- From level 1 to level 2. -/
def P2 (x : Fin 5 → R) (D : ℕ → ℕ → R) (a b : ℕ) : R :=
  ((List.range 10).map fun k => mon x (cos.getD k 0) * o2 (sp1.getD k []) (sp1.getD k []) x x D a b).sum
theorem P1_add (x : Fin 5 → R) (D E : ℕ → ℕ → R) (a b : ℕ) : P1 x (fun a b => D a b + E a b) a b = P1 x D a b + P1 x E a b := by
  simp only [P1, o2_add, mul_add]
  exact List.sum_map_add

/-- All targets of the rows below `n` are below `m`. -/
def tgtB (n m : ℕ) (T : Tb) : Bool := (List.range n).all fun a => (T.getD a []).all fun e => Nat.blt e.t m
theorem tgtB_spec {n m : ℕ} {T : Tb} (h : tgtB n m T = true) {a : ℕ} (ha : a < n) : ∀ e ∈ T.getD a [], e.t < m := fun e he => by
  have h1 := List.all_eq_true.mp h a (List.mem_range.mpr ha)
  have h2 := List.all_eq_true.mp h1 e he
  simpa [Nat.blt_eq] using h2
theorem o2_congr {n m : ℕ} {S : Tb} (h : tgtB n m S = true) (x x' : Fin 5 → R) {D E : ℕ → ℕ → R}
    (he : ∀ a < m, ∀ b < m, D a b = E a b) {a b : ℕ} (ha : a < n) (hb : b < n) : o2 S S x x' D a b = o2 S S x x' E a b :=
  sum1_congr _ _ _ fun e h1 => sum1_congr _ _ _ fun e' h2 => he _ (tgtB_spec h ha e h1) _ (tgtB_spec h hb e' h2)

theorem tgt0 : tgtB 52 52 st0 = true := by decide +kernel
theorem tgtS : ((List.range 10).all fun k => tgtB 52 34 (sp0.getD k [])) = true := by decide +kernel
theorem P1_congr (x : Fin 5 → R) {D E : ℕ → ℕ → R} (he : ∀ a < 34, ∀ b < 34, D a b = E a b) {a b : ℕ} (ha : a < 52) (hb : b < 52) :
    P1 x D a b = P1 x E a b := by
  unfold P1; congr 1
  refine List.map_congr_left fun k hk => ?_
  rw [o2_congr (List.all_eq_true.mp tgtS k hk) x x he ha hb]

theorem P1_comm (x z z' : Fin 5 → R) (D : ℕ → ℕ → R) {a b : ℕ} (ha : a < 52) (hb : b < 52) :
    o2 st0 st0 z z' (P1 x D) a b = P1 x (o2 st1 st1 z z' D) a b := by
  unfold P1
  rw [o2_lsum]; congr 1
  refine List.map_congr_left fun k hk => ?_
  rw [o2_mul, o2_comm st0 (sp0.getD k []) st1 (sp0.getD k []) x z z' D a b
    (fun f => C1 x z (List.mem_range.mp hk) ha f) (fun f => C1 x z' (List.mem_range.mp hk) hb f)]
theorem P2_comm (x z z' : Fin 5 → R) (D : ℕ → ℕ → R) {a b : ℕ} (ha : a < 34) (hb : b < 34) :
    o2 st1 st1 z z' (P2 x D) a b = P2 x (o2 st2 st2 z z' D) a b := by
  unfold P2
  rw [o2_lsum]; congr 1
  refine List.map_congr_left fun k hk => ?_
  rw [o2_mul, o2_comm st1 (sp1.getD k []) st2 (sp1.getD k []) x z z' D a b
    (fun f => C2 x z (List.mem_range.mp hk) ha f) (fun f => C2 x z' (List.mem_range.mp hk) hb f)]

/-! ## The start pair and level 3 -/

/-- The start state. -/
def d0 (a : ℕ) : R := if a = 0 then 1 else 0
/-- `1 +` the sum of the weights. -/
def sw (x : Fin 5 → R) : R := 1 + ∑ i, x i
theorem st0_zero : ((List.range 52).all fun a => ((st0.getD a []).filter fun e => Nat.beq e.t 0).map (fun e => (e.s, e.c)) ==
    if a = 0 then [(false, 0), (false, 1), (false, 3), (false, 9), (false, 27), (false, 81)] else []) = true := by decide +kernel
theorem rowv_d0 (x : Fin 5 → R) (r : List En) : rowv x r d0 =
    (((r.filter fun e => Nat.beq e.t 0).map fun e => (e.s, e.c)).map fun q => sg q.1 * mon x q.2).sum := by
  induction r with
  | nil => simp
  | cons e r ih =>
    rw [rowv_cons, ih, List.filter_cons, En.val_eq, d0]
    by_cases h : e.t = 0
    · simp [h]
    · have : Nat.beq e.t 0 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h
      simp [h, this]
theorem st0_d0 (x : Fin 5 → R) {a : ℕ} (ha : a < 52) : sum1 x st0 a d0 = d0 a * sw x := by
  have h := List.all_eq_true.mp st0_zero a (List.mem_range.mpr ha)
  rw [sum1_row, rowv_d0, eq_of_beq h]
  by_cases h0 : a = 0
  · simp only [h0, ite_true, d0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sw, sg, Bool.false_eq_true, ite_false,
      mon, dg, Fin.prod_univ_five, Fin.sum_univ_five]
    norm_num; ring
  · simp [h0, d0]
theorem o2_d0 (z z' : Fin 5 → R) (c : R) {a b : ℕ} (ha : a < 52) (hb : b < 52) :
    o2 st0 st0 z z' (fun a b => d0 a * d0 b * c) a b = d0 a * d0 b * (sw z * sw z' * c) := by
  have : (fun a b => d0 a * d0 b * c : ℕ → ℕ → R) = fun a b => c * (d0 a * d0 b) := by funext a b; ring
  rw [this, o2_mul, o2_prod, st0_d0 z ha, st0_d0 z' hb]; ring

/-- The special entries of level 3 (the first 36 entries of a row of `k3R` are those of an ordinary vertex). -/
def k3s : Tb := k3R.map (·.drop 36)
theorem k3a : tgtB 1 10 [k30] = true := by decide +kernel
theorem k3b : ((List.range 10).all fun a => (k3s.getD a []).all fun e => Nat.ble 10 e.t && Nat.blt e.t 47) = true := by decide +kernel
theorem k3c : ((List.range 47).all fun a => Nat.blt a 10 || (k3s.getD a []).all fun e => Nat.ble 47 e.t && Nat.blt e.t 56) = true := by
  decide +kernel
theorem k3d : ((List.range 56).all fun a => Nat.blt a 47 || (k3s.getD a []).isEmpty) = true := by decide +kernel

variable (n : (Fin 5 → R) → Fin 5 → R)
/-- Multiplication by the factor of an ordinary vertex at level 3. -/
def ml (z : Fin 5 → R) : R →+ R := AddMonoidHom.mulLeft (sw (n z) * sw z)
theorem ml_apply (z : Fin 5 → R) (c : R) : ml n z c = sw (n z) * sw z * c := rfl
theorem Bo_ml (l : List (Fin 5 → R)) (c : R) : Bo (ml n) l c = (l.map fun z => sw (n z) * sw z).prod * c := by
  induction l with
  | nil => simp
  | cons z l ih => rw [Bo_cons, ih, ml_apply]; simp; ring
theorem sum1_Bo (x : Fin 5 → R) (T : Tb) (a : ℕ) (l : List (Fin 5 → R)) (F : ℕ → R) :
    sum1 x T a (fun t => Bo (ml n) l (F t)) = Bo (ml n) l (sum1 x T a F) := by simp only [Bo_ml, sum1_mul]
theorem sum1_S1 (x : Fin 5 → R) (T : Tb) (a : ℕ) (l : List (Fin 5 → R)) (F : ℕ → (Fin 5 → R) → R) :
    sum1 x T a (fun t => S1 (ml n) (F t) l) = S1 (ml n) (fun w => sum1 x T a fun t => F t w) l := by
  induction l with
  | nil => simp [S1, sum1_zero]
  | cons z l ih => simp only [S1, sum1_plus, sum1_Bo, ml_apply, sum1_mul, ih]
theorem sum1_S2 (x : Fin 5 → R) (T : Tb) (a : ℕ) (l : List (Fin 5 → R)) (F : ℕ → (Fin 5 → R) → (Fin 5 → R) → R) :
    sum1 x T a (fun t => S2 (ml n) (F t) l) = S2 (ml n) (fun v w => sum1 x T a fun t => F t v w) l := by
  induction l with
  | nil => simp [S2, sum1_zero]
  | cons z l ih => simp only [S2, sum1_plus, sum1_S1, ml_apply, sum1_mul, ih]

/-! ## The system -/

/-- The recursion of a run and its values for the empty list, given by functionals `G0, G1, G2` of the partitions. -/
structure Sys (V : List (Fin 5 → R) → St R) (G0 : Lb → Lb → R) (G1 : (Fin 5 → R) → Lb → Lb → R)
    (G2 : (Fin 5 → R) → (Fin 5 → R) → Lb → Lb → R) : Prop where
  r0 : ∀ (z : Fin 5 → R) (l : List (Fin 5 → R)) (a b : ℕ), V (z :: l) 0 a b = o2 st0 st0 (n z) z (V l 0) a b + d0 a * d0 b * sum1 z [k30] 0 (fun t => V l 3 t 0) + P1 z (V l 1) a b
  r1 : ∀ (z : Fin 5 → R) (l : List (Fin 5 → R)) (a b : ℕ), V (z :: l) 1 a b = o2 st1 st1 (n z) z (V l 1) a b + P2 z (V l 2) a b
  r2 : ∀ (z : Fin 5 → R) (l : List (Fin 5 → R)) (a b : ℕ), V (z :: l) 2 a b = o2 st2 st2 (n z) z (V l 2) a b
  r3 : ∀ (z : Fin 5 → R) (l : List (Fin 5 → R)) (t : ℕ), t < 56 → V (z :: l) 3 t 0 = sw (n z) * sw z * V l 3 t 0 + sum1 z k3s t (fun t' => V l 3 t' 0)
  e0 : ∀ a < 52, ∀ b < 52, V [] 0 a b = G0 (lab a) (lab b)
  e1 : ∀ x : Fin 5 → R, ∀ a < 52, ∀ b < 52, P1 x (V [] 1) a b = G1 x (lab a) (lab b)
  e2 : ∀ x v : Fin 5 → R, ∀ a < 52, ∀ b < 52, P1 x (P2 v (V [] 2)) a b = G2 x v (lab a) (lab b)
  e3 : ∀ t < 47, V [] 3 t 0 = 0
  at0 : ∀ (z : Fin 5 → R) (F : Lb → R), ∀ a < 52, att z F (lab a) = sum1 z st0 a fun t => F (lab t)

variable {n} {V : List (Fin 5 → R) → St R} {G0 : Lb → Lb → R} {G1 : (Fin 5 → R) → Lb → Lb → R}
  {G2 : (Fin 5 → R) → (Fin 5 → R) → Lb → Lb → R}
/-- An ordinary vertex on both copies. -/
abbrev Ao (n : (Fin 5 → R) → Fin 5 → R) (z : Fin 5 → R) : (Lb → Lb → R) →+ (Lb → Lb → R) := A2 (n z) z

theorem Sys.lift (h : Sys n V G0 G1 G2) (z z' : Fin 5 → R) (Φ : Lb → Lb → R) {D : ℕ → ℕ → R} (hD : ∀ a < 52, ∀ b < 52, D a b = Φ (lab a) (lab b))
    {a b : ℕ} (ha : a < 52) (hb : b < 52) : o2 st0 st0 z z' D a b = A2 z z' Φ (lab a) (lab b) := by
  rw [o2_congr tgt0 z z' hD ha hb, A2_apply, h.at0 z _ a ha]
  simp only [h.at0 z' _ b hb]; rfl

theorem Sys.l2 (h : Sys n V G0 G1 G2) (x v : Fin 5 → R) (l : List (Fin 5 → R)) :
    ∀ a < 52, ∀ b < 52, P1 x (P2 v (V l 2)) a b = Bo (Ao n) l (G2 x v) (lab a) (lab b) := by
  induction l with
  | nil => exact h.e2 x v
  | cons z l ih =>
    intro a ha b hb
    have e : V (z :: l) 2 = o2 st2 st2 (n z) z (V l 2) := by funext a b; exact h.r2 z l a b
    rw [e, Bo_cons, ← h.lift (n z) z _ ih ha hb, P1_comm _ _ _ _ ha hb]
    exact P1_congr x (fun c hc d hd => (P2_comm v (n z) z _ hc hd).symm) ha hb

theorem Sys.l1 (h : Sys n V G0 G1 G2) (x : Fin 5 → R) (l : List (Fin 5 → R)) :
    ∀ a < 52, ∀ b < 52, P1 x (V l 1) a b = (Bo (Ao n) l (G1 x) + S1 (Ao n) (G2 x) l) (lab a) (lab b) := by
  induction l with
  | nil => intro a ha b hb; simpa [S1] using h.e1 x a ha b hb
  | cons z l ih =>
    intro a ha b hb
    have e : V (z :: l) 1 = fun a b => o2 st1 st1 (n z) z (V l 1) a b + P2 z (V l 2) a b := by funext a b; exact h.r1 z l a b
    rw [e, P1_add, ← P1_comm _ _ _ _ ha hb, h.lift (n z) z _ ih ha hb, h.l2 x z l a ha b hb, map_add, Bo_cons, S1]
    simp only [Pi.add_apply]; ring

/-- Level 3 on the empty list. -/
abbrev f3 (V : List (Fin 5 → R) → St R) (t : ℕ) : R := V [] 3 t 0
/-- The polynomial of three special vertices. -/
def ee3 (f : ℕ → R) (x v w : Fin 5 → R) : R := sum1 x [k30] 0 fun t => sum1 v k3s t fun t' => sum1 w k3s t' f

theorem Sys.t3 (h : Sys n V G0 G1 G2) (l : List (Fin 5 → R)) : ∀ t, 47 ≤ t → t < 56 → V l 3 t 0 = Bo (ml n) l (f3 V t) := by
  induction l with
  | nil => intros; rfl
  | cons z l ih =>
    intro t h1 h2
    have h3 := List.all_eq_true.mp k3d t (List.mem_range.mpr h2)
    have h4 : Nat.blt t 47 = false := by rw [← Bool.not_eq_true, Nat.blt_eq]; omega
    rw [h4, Bool.false_or, List.isEmpty_iff] at h3
    rw [h.r3 z l t h2, ih t h1 h2, sum1_row, h3, rowv_nil, add_zero, Bo_cons, ml_apply]
theorem Sys.t2 (h : Sys n V G0 G1 G2) (l : List (Fin 5 → R)) :
    ∀ t, 10 ≤ t → t < 47 → V l 3 t 0 = S1 (ml n) (fun w => sum1 w k3s t (f3 V)) l := by
  induction l with
  | nil => intro t _ h2; exact h.e3 t h2
  | cons z l ih =>
    intro t h1 h2
    have h3 := List.all_eq_true.mp k3c t (List.mem_range.mpr h2)
    have h4 : Nat.blt t 10 = false := by rw [← Bool.not_eq_true, Nat.blt_eq]; omega
    rw [h4, Bool.false_or] at h3
    rw [h.r3 z l t (by omega), ih t h1 h2, S1, ml_apply, add_comm, ← sum1_Bo]
    congr 1
    refine sum1_congr _ _ _ fun e he => ?_
    have h5 := List.all_eq_true.mp h3 e he
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h5
    exact h.t3 l _ h5.1 h5.2
theorem Sys.t1 (h : Sys n V G0 G1 G2) (l : List (Fin 5 → R)) :
    ∀ t < 10, V l 3 t 0 = S2 (ml n) (fun v w => sum1 v k3s t fun t' => sum1 w k3s t' (f3 V)) l := by
  induction l with
  | nil => intro t h2; exact h.e3 t (by omega)
  | cons z l ih =>
    intro t h2
    have h3 := List.all_eq_true.mp k3b t (List.mem_range.mpr h2)
    rw [h.r3 z l t (by omega), ih t h2, S2, ml_apply, add_comm, ← sum1_S1]
    congr 1
    refine sum1_congr _ _ _ fun e he => ?_
    have h5 := List.all_eq_true.mp h3 e he
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h5
    exact h.t2 l _ h5.1 h5.2
theorem Sys.t0 (h : Sys n V G0 G1 G2) (x : Fin 5 → R) (l : List (Fin 5 → R)) :
    sum1 x [k30] 0 (fun t => V l 3 t 0) = S2 (ml n) (ee3 (f3 V) x) l := by
  have e : sum1 x [k30] 0 (fun t => V l 3 t 0) =
      sum1 x [k30] 0 fun t => S2 (ml n) (fun v w => sum1 v k3s t fun t' => sum1 w k3s t' (f3 V)) l :=
    sum1_congr x [k30] 0 fun e he => h.t1 l e.t (tgtB_spec k3a (by norm_num) e he)
  rw [e, sum1_S2]; rfl

/-- The run from any pair of partitions. -/
theorem Sys.main (h : Sys n V G0 G1 G2) (l : List (Fin 5 → R)) : ∀ a < 52, ∀ b < 52,
    V l 0 a b = (Bo (Ao n) l G0 + S1 (Ao n) G1 l + S2 (Ao n) G2 l) (lab a) (lab b) + d0 a * d0 b * S3 (ml n) (ee3 (f3 V)) l := by
  induction l with
  | nil => intro a ha b hb; simpa [S1, S2, S3] using h.e0 a ha b hb
  | cons z l ih =>
    intro a ha b hb
    have e : o2 st0 st0 (n z) z (V l 0) a b = o2 st0 st0 (n z) z (fun a b => (Bo (Ao n) l G0 + S1 (Ao n) G1 l + S2 (Ao n) G2 l) (lab a) (lab b)
        + d0 a * d0 b * S3 (ml n) (ee3 (f3 V)) l) a b := o2_congr tgt0 _ _ ih ha hb
    rw [h.r0, e, o2_add, o2_d0 _ _ _ ha hb, h.lift (n z) z (Bo (Ao n) l G0 + S1 (Ao n) G1 l + S2 (Ao n) G2 l) (fun _ _ _ _ => rfl) ha hb,
      h.l1 z l a ha b hb, h.t0 z l, map_add, map_add, Bo_cons, S1, S2, S3, ml_apply]
    simp only [Pi.add_apply]; ring
end
end CoverFour.Automaton
