import CoverFour.Automaton.Functionals

/-!
# The operators of the automaton as readable formulas

Nothing here depends on the certificate; everything holds over every commutative ring and for every functional `D`. The folder `Meaning`
uses only these formulas for `run blR (ini tmR y)` and `run blZ (ini tmZ y)`, and does not unfold the lists of blocks.
* `run_nil`, `run_cons`;
* `opR0 .. opR3`, `opZ0 .. opZ3`: one outside vertex, by level. `nog x` is the vertex without its mass (first copy in (I2));
* `iniR0 .. iniR3`, `iniZ0 .. iniZ3`: the empty list.
-/

open Finset

set_option maxRecDepth 100000
namespace CoverFour.Automaton.Formulas
open En

section
variable {R : Type*} [CommRing R]

theorem run_nil (bl : List (List Blk)) (D : St R) : run bl D [] = D := rfl
theorem run_cons (bl : List (List Blk)) (D : St R) (x : Fin 5 → R) (l : List (Fin 5 → R)) :
    run bl D (x :: l) = op x bl (run bl D l) := rfl

/-! ## Sums over the entries of a row -/

theorem sum1_eq (x : Fin 5 → R) (T : Tb) (a : ℕ) (f : ℕ → R) :
    sum1 x T a f = ((T.getD a []).map fun e => e.val x * f e.t).sum := rfl
theorem sum1_out (x : Fin 5 → R) {T : Tb} {a : ℕ} (h : T.length ≤ a) (f : ℕ → R) : sum1 x T a f = 0 := by
  rw [sum1_eq, List.getD_eq_default _ _ h]; rfl
theorem sum1_congr (x : Fin 5 → R) (T : Tb) (a : ℕ) {f g : ℕ → R} (h : ∀ e ∈ T.getD a [], f e.t = g e.t) :
    sum1 x T a f = sum1 x T a g := by
  rw [sum1_eq, sum1_eq]
  exact congrArg List.sum (List.map_congr_left fun e he => by rw [h e he])
theorem sum1_mul (x : Fin 5 → R) (T : Tb) (a : ℕ) (f : ℕ → R) (c : R) : sum1 x T a (fun t => f t * c) = sum1 x T a f * c := by
  simp only [sum1_eq, ← List.sum_map_mul_right, mul_assoc]
theorem sum1_mul_left (x : Fin 5 → R) (T : Tb) (a : ℕ) (f : ℕ → R) (c : R) : sum1 x T a (fun t => c * f t) = c * sum1 x T a f := by
  simp only [sum1_eq, ← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun e _ => by ring)
theorem sum1_zero (x : Fin 5 → R) (T : Tb) (a : ℕ) : sum1 x T a (fun _ => (0 : R)) = 0 := by simp [sum1_eq]
theorem sum1_fadd (x : Fin 5 → R) (T : Tb) (a : ℕ) (f g : ℕ → R) : sum1 x T a (fun t => f t + g t) = sum1 x T a f + sum1 x T a g := by
  simp only [sum1_eq, mul_add, List.sum_map_add]
theorem sum1_fsum {ι : Type*} (s : Finset ι) (x : Fin 5 → R) (T : Tb) (a : ℕ) (f : ι → ℕ → R) :
    sum1 x T a (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, sum1 x T a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sum1_zero]
  | insert i s hi ih => simp only [Finset.sum_insert hi, sum1_fadd, ih]

theorem mem_row {T : Tb} {p : En → Bool} (h : T.all (·.all p) = true) (a : ℕ) : ∀ e ∈ T.getD a [], p e = true := by
  intro e he
  by_cases ha : a < T.length
  · rw [List.getD_eq_getElem _ _ ha] at he
    exact List.all_eq_true.mp (List.all_eq_true.mp h _ (List.getElem_mem ha)) e he
  · rw [List.getD_eq_default _ _ (not_lt.mp ha)] at he; simp at he

def eqE : En → En → Bool
  | e0 c t, e0 c' t' => Nat.beq c c' && Nat.beq t t'
  | e1 c t, e1 c' t' => Nat.beq c c' && Nat.beq t t'
  | _, _ => false
theorem eqE_eq {a b : En} (h : eqE a b = true) : a = b := by
  cases a <;> cases b <;> simp_all [eqE, Nat.beq_eq]
/-- Equality of rows as a computation. -/
def eqL : List En → List En → Bool
  | [], [] => true
  | a :: l, b :: m => eqE a b && eqL l m
  | _, _ => false
theorem eqL_eq {l m : List En} (h : eqL l m = true) : l = m := by
  induction l generalizing m with
  | nil => cases m <;> simp_all [eqL]
  | cons a l ih =>
    cases m with
    | nil => simp [eqL] at h
    | cons b m => rw [eqL, Bool.and_eq_true] at h; rw [eqE_eq h.1, ih h.2]
/-- Equality of the rows below `n`. -/
def eqN (n : ℕ) (f g : ℕ → List En) : Bool := (List.range n).all fun a => eqL (f a) (g a)
theorem eqN_eq {n : ℕ} {f g : ℕ → List En} (h : eqN n f g = true) (a : ℕ) (ha : a < n) : f a = g a :=
  eqL_eq (List.all_eq_true.mp h a (List.mem_range.mpr ha))
/-- Equality of tables. -/
def eqT : Tb → Tb → Bool
  | [], [] => true
  | a :: l, b :: m => eqL a b && eqT l m
  | _, _ => false
theorem eqT_eq {l m : Tb} (h : eqT l m = true) : l = m := by
  induction l generalizing m with
  | nil => cases m <;> simp_all [eqT]
  | cons a l ih =>
    cases m with
    | nil => simp [eqT] at h
    | cons b m => rw [eqT, Bool.and_eq_true] at h; rw [eqL_eq h.1, ih h.2]

/-- No digit of a code exceeds 2 when the monomial `k` is multiplied in. -/
def nc (k : ℕ) (T : Tb) : Bool := T.all (·.all fun e => ([0, 1, 2, 3, 4] : List (Fin 5)).all fun i => Nat.beq (dg (e.c + k) i) (dg e.c i + dg k i))
theorem mon_add (x : Fin 5 → R) {c k : ℕ} (h : ∀ i, dg (c + k) i = dg c i + dg k i) : mon x (c + k) = mon x k * mon x c := by
  simp only [mon, h, pow_add, Finset.prod_mul_distrib, mul_comm]
theorem sum1_addc (x : Fin 5 → R) {k : ℕ} {T : Tb} (h : nc k T = true) (a : ℕ) (f : ℕ → R) :
    sum1 x (addc k T) a f = mon x k * sum1 x T a f := by
  have h1 := mem_row h a
  have h2 : (addc k T).getD a [] = (T.getD a []).map fun e => match e with | e0 c t => e0 (c + k) t | e1 c t => e1 (c + k) t :=
    List.getD_map (d := []) ..
  rw [sum1_eq, sum1_eq, h2, List.map_map, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun e he => ?_)
  have h3 : ∀ i, dg (e.c + k) i = dg e.c i + dg k i := by
    have := h1 e he
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Nat.beq_eq] at this
    intro i; fin_cases i
    exacts [this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2]
  cases e with
  | e0 c t => have h4 := mon_add x h3; simp only [En.c] at h4; simp only [Function.comp, En.val, En.t, h4]; ring
  | e1 c t => have h4 := mon_add x h3; simp only [En.c] at h4; simp only [Function.comp, En.val, En.t, h4]; ring

def lt243 (T : Tb) : Bool := T.all (·.all fun e => Nat.blt e.c 243)
theorem mon_nog (x : Fin 5 → R) {c : ℕ} (h : c < 243) : mon (nog x) c = if c < 81 then mon x c else 0 := by
  have h4 : dg c 4 = c / 81 := by simp only [dg]; norm_num; omega
  split_ifs with h1
  · refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i = 4
    · subst hi; rw [h4, Nat.div_eq_of_lt h1, pow_zero, pow_zero]
    · rw [nog, Function.update_of_ne hi]
  · refine Finset.prod_eq_zero (Finset.mem_univ 4) ?_
    rw [nog, Function.update_self, h4]
    exact zero_pow (by omega)
theorem sum1_noM (x : Fin 5 → R) {T : Tb} (h : lt243 T = true) (a : ℕ) (f : ℕ → R) : sum1 x (noM T) a f = sum1 (nog x) T a f := by
  have h1 := mem_row h a
  have h2 : (noM T).getD a [] = (T.getD a []).filter fun e => Nat.blt e.c 81 := List.getD_map (d := []) ..
  rw [sum1_eq, sum1_eq, h2]
  generalize T.getD a [] = r at h1
  induction r with
  | nil => rfl
  | cons e r ih =>
    have he := h1 e List.mem_cons_self
    rw [Nat.blt_eq] at he
    have hv : e.val (nog x) = if e.c < 81 then e.val x else 0 := by
      cases e with
      | e0 c t => exact mon_nog x he
      | e1 c t =>
        have h4 := mon_nog x he
        simp only [En.c] at h4
        change -mon (nog x) c = if c < 81 then -mon x c else 0
        rw [h4]; by_cases h5 : c < 81 <;> simp [h5]
    have hr := ih fun e' h' => h1 e' (List.mem_cons_of_mem _ h')
    by_cases hc : e.c < 81
    · rw [List.filter_cons_of_pos (by rw [Nat.blt_eq]; exact hc), List.map_cons, List.sum_cons, hr, List.map_cons, List.sum_cons, hv, ite_eq_left hc]
    · rw [List.filter_cons_of_neg (by rw [Nat.blt_eq]; exact hc), hr, List.map_cons, List.sum_cons, hv, ite_eq_right hc, zero_mul, zero_add]

/-! ## The edge sets at a special vertex -/

/-- The place of the edge set `s` in the lists `cos`, `sp0`, `sp1`; 10 (outside the lists) for `inr (i, j)` with `j ≤ i`. -/
def ixk : Ix → ℕ
  | .inl i => i
  | .inr (i, j) => if i < j then (if i = 0 then 3 + j else if i = 1 then 5 + j else 9) else 10
/-- Level 0 to 1 and level 1 to 2, a special vertex with edge set `s`; the factor `co x s` is NOT in the table. -/
def spt0 (s : Ix) : Tb := sp0.getD (ixk s) []
def spt1 (s : Ix) : Tb := sp1.getD (ixk s) []
/-- The four weights of an outside vertex. -/
def w4 (x : Fin 5 → R) : Fin 4 → R := fun i => x i.castSucc

theorem sum_ix (x : Fin 4 → R) (f : ℕ → R) : ∑ s : Ix, co x s * f (ixk s) =
    x 0 * f 0 + (x 1 * f 1 + (x 2 * f 2 + (x 3 * f 3 + (x 0 * x 1 * f 4 + (x 0 * x 2 * f 5 + (x 0 * x 3 * f 6 + (x 1 * x 2 * f 7
      + (x 1 * x 3 * f 8 + x 2 * x 3 * f 9)))))))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_four, co, ixk]
  simp [Fin.lt_def]
  ring

/-- The blocks of the special vertices. -/
def spB (dst n : ℕ) (sp : List Tb) : List Blk := List.zipWith (fun k T => ⟨dst, n, n, addc k T, T⟩) cos sp

theorem spB_sum (x : Fin 5 → R) (dst n : ℕ) (sp : List Tb) (hl : sp = (List.range 10).map fun k => sp.getD k [])
    (h : (List.range 10).all (fun k => nc (cos.getD k 0) (sp.getD k [])) = true) (D : St R) (a b : ℕ) :
    ((spB dst n sp).map fun B => opB x B D a b).sum =
      ∑ s : Ix, co (w4 x) s * sum1 x (sp.getD (ixk s) []) a fun a' => sum1 x (sp.getD (ixk s) []) b fun b' => D dst a' b' := by
  rw [sum_ix (w4 x) fun k => sum1 x (sp.getD k []) a fun a' => sum1 x (sp.getD k []) b fun b' => D dst a' b']
  have h' : ∀ k < 10, nc (cos.getD k 0) (sp.getD k []) = true := fun k hk => List.all_eq_true.mp h k (List.mem_range.mpr hk)
  have e : spB dst n sp = (List.range 10).map fun k => ⟨dst, n, n, addc (cos.getD k 0) (sp.getD k []), sp.getD k []⟩ := by
    unfold spB; generalize hT : (fun k => sp.getD k []) = T at hl
    have hT' : ∀ k, sp.getD k [] = T k := fun k => congrFun hT k
    simp only [hT']; rw [hl]; rfl
  have m0 : mon x (cos.getD 0 0) = w4 x 0 := by simp [mon, cos, dg, Fin.prod_univ_five, w4]
  have m1 : mon x (cos.getD 1 0) = w4 x 1 := by simp [mon, cos, dg, Fin.prod_univ_five, w4]
  have m2 : mon x (cos.getD 2 0) = w4 x 2 := by simp [mon, cos, dg, Fin.prod_univ_five, w4]
  have m3 : mon x (cos.getD 3 0) = w4 x 3 := by simp [mon, cos, dg, Fin.prod_univ_five, w4]
  have m4 : mon x (cos.getD 4 0) = w4 x 0 * w4 x 1 := by simp [mon, cos, dg, Fin.prod_univ_five, w4]
  have m5 : mon x (cos.getD 5 0) = w4 x 0 * w4 x 2 := by simp [mon, cos, dg, Fin.prod_univ_five, w4]
  have m6 : mon x (cos.getD 6 0) = w4 x 0 * w4 x 3 := by simp [mon, cos, dg, Fin.prod_univ_five, w4]
  have m7 : mon x (cos.getD 7 0) = w4 x 1 * w4 x 2 := by simp [mon, cos, dg, Fin.prod_univ_five, w4]
  have m8 : mon x (cos.getD 8 0) = w4 x 1 * w4 x 3 := by simp [mon, cos, dg, Fin.prod_univ_five, w4]
  have m9 : mon x (cos.getD 9 0) = w4 x 2 * w4 x 3 := by simp [mon, cos, dg, Fin.prod_univ_five, w4]
  rw [e, List.map_map, show List.range 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Function.comp, opB]
  rw [sum1_addc x (h' 0 (by norm_num)), sum1_addc x (h' 1 (by norm_num)), sum1_addc x (h' 2 (by norm_num)), sum1_addc x (h' 3 (by norm_num)),
    sum1_addc x (h' 4 (by norm_num)), sum1_addc x (h' 5 (by norm_num)), sum1_addc x (h' 6 (by norm_num)), sum1_addc x (h' 7 (by norm_num)),
    sum1_addc x (h' 8 (by norm_num)), sum1_addc x (h' 9 (by norm_num)), m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, add_zero]

/-! ## One outside vertex -/

/-- The entry into level 3, only from the start pair. -/
def in3 (x : Fin 5 → R) (D : St R) (a b : ℕ) : R := if a = 0 ∧ b = 0 then sum1 x [k30] 0 fun t => D 3 t 0 else 0
theorem b03_eq (x : Fin 5 → R) (D : St R) (a b : ℕ) : opB x b03 D a b = in3 x D a b := by
  have h1 : ∀ f : ℕ → R, sum1 x one1 0 f = f 0 := fun f => by simp [sum1_eq, one1, En.val, En.t, mon, dg]
  unfold in3 opB
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · subst ha; subst hb; simp only [b03, h1, and_self, ite_true]
    · rw [ite_eq_right (by tauto)]
      have : ∀ f : ℕ → R, sum1 x b03.B b f = 0 := fun f => sum1_out x (by simp [b03, one1]; omega) f
      simp only [this, sum1_zero]
  · rw [ite_eq_right (by tauto)]; exact sum1_out x (by simp [b03]; omega) _

theorem opR0 (x : Fin 5 → R) (D : St R) (a b : ℕ) : op x blR D 0 a b =
    (sum1 x st0 a fun a' => sum1 x st0 b fun b' => D 0 a' b') + in3 x D a b
      + ∑ s : Ix, co (w4 x) s * sum1 x (spt0 s) a fun a' => sum1 x (spt0 s) b fun b' => D 1 a' b' := by
  have h := spB_sum x 1 34 sp0 rfl (by decide +kernel) D a b
  rw [← b03_eq, add_assoc]
  simp only [spt0]; rw [← h]; rfl
theorem opZ0 (x : Fin 5 → R) (D : St R) (a b : ℕ) : op x blZ D 0 a b =
    (sum1 (nog x) st0 a fun a' => sum1 x st0 b fun b' => D 0 a' b') + in3 x D a b
      + ∑ s : Ix, co (w4 x) s * sum1 x (spt0 s) a fun a' => sum1 x (spt0 s) b fun b' => D 1 a' b' := by
  have h := spB_sum x 1 34 sp0 rfl (by decide +kernel) D a b
  rw [← b03_eq, add_assoc, ← sum1_noM x (by decide +kernel)]
  simp only [spt0]; rw [← h]; rfl
theorem opR1 (x : Fin 5 → R) (D : St R) (a b : ℕ) : op x blR D 1 a b =
    (sum1 x st1 a fun a' => sum1 x st1 b fun b' => D 1 a' b')
      + ∑ s : Ix, co (w4 x) s * sum1 x (spt1 s) a fun a' => sum1 x (spt1 s) b fun b' => D 2 a' b' := by
  have h := spB_sum x 2 18 sp1 rfl (by decide +kernel) D a b
  simp only [spt1]; rw [← h]; rfl
theorem opZ1 (x : Fin 5 → R) (D : St R) (a b : ℕ) : op x blZ D 1 a b =
    (sum1 (nog x) st1 a fun a' => sum1 x st1 b fun b' => D 1 a' b')
      + ∑ s : Ix, co (w4 x) s * sum1 x (spt1 s) a fun a' => sum1 x (spt1 s) b fun b' => D 2 a' b' := by
  have h := spB_sum x 2 18 sp1 rfl (by decide +kernel) D a b
  rw [← sum1_noM x (by decide +kernel)]
  simp only [spt1]; rw [← h]; rfl
theorem opR2 (x : Fin 5 → R) (D : St R) (a b : ℕ) : op x blR D 2 a b = sum1 x st2 a fun a' => sum1 x st2 b fun b' => D 2 a' b' :=
  add_zero _
theorem opZ2 (x : Fin 5 → R) (D : St R) (a b : ℕ) : op x blZ D 2 a b = sum1 (nog x) st2 a fun a' => sum1 x st2 b fun b' => D 2 a' b' := by
  rw [← sum1_noM x (by decide +kernel)]; exact add_zero _

/-! ## Level 3: the vertices that are not special give one factor -/

/-- The next special vertex at level 3 (`k3R` without its idle entries, which keep the row). -/
def k3S : Tb := (List.range 56).map fun t => (k3R.getD t []).filter fun e => !Nat.beq e.t t
/-- Codes of the 36 entries of `(1 + sum x) ^ 2`, and of the 30 entries of `(1 + sum without mass) (1 + sum)`. -/
def idR : List ℕ := ((k3R.getD 0 []).filter fun e => Nat.beq e.t 0).map En.c
def idZ : List ℕ := ((k3Z.getD 0 []).filter fun e => Nat.beq e.t 0).map En.c

theorem sum_split (x : Fin 5 → R) (r : List En) (p : En → Bool) (f : ℕ → R) : (r.map fun e => e.val x * f e.t).sum =
    ((r.filter p).map fun e => e.val x * f e.t).sum + ((r.filter fun e => !p e).map fun e => e.val x * f e.t).sum := by
  induction r with
  | nil => simp
  | cons e r ih => by_cases h : p e = true <;> simp [h, ih] <;> ring

theorem k3_split (x : Fin 5 → R) (T : Tb) (id : List ℕ) (hl : T.length = 56)
    (h1 : ∀ t < 56, (T.getD t []).filter (fun e => Nat.beq e.t t) = id.map fun c => e0 c t)
    (h2 : ∀ t < 56, (T.getD t []).filter (fun e => !Nat.beq e.t t) = k3S.getD t []) (t : ℕ) (f : ℕ → R) :
    sum1 x T t f = (if t < 56 then (id.map (mon x)).sum * f t else 0) + sum1 x k3S t f := by
  split_ifs with ht
  · rw [sum1_eq, sum_split x _ (fun e => Nat.beq e.t t), h1 t ht, h2 t ht, List.map_map, ← List.sum_map_mul_right]; rfl
  · rw [sum1_out x (by omega), sum1_out x (by simp [k3S]; omega), add_zero]

theorem k3R_eq (x : Fin 5 → R) (t : ℕ) (f : ℕ → R) :
    sum1 x k3R t f = (if t < 56 then (1 + ∑ i, x i) ^ 2 * f t else 0) + sum1 x k3S t f := by
  rw [k3_split x k3R idR (by decide +kernel) (eqN_eq (by decide +kernel)) (eqN_eq (by decide +kernel))]
  have : (idR.map (mon x)).sum = (1 + ∑ i, x i) ^ 2 := by
    rw [show idR = [0, 1, 1, 2, 3, 3, 4, 4, 6, 9, 9, 10, 10, 12, 12, 18, 27, 27, 28, 28, 30, 30, 36, 36, 54, 81, 81, 82, 82, 84, 84,
      90, 90, 108, 108, 162] by decide +kernel]
    simp [mon, dg, Fin.prod_univ_five, Fin.sum_univ_five]; ring
  rw [this]
theorem k3Z_eq (x : Fin 5 → R) (t : ℕ) (f : ℕ → R) :
    sum1 x k3Z t f = (if t < 56 then (1 + ∑ i, nog x i) * (1 + ∑ i, x i) * f t else 0) + sum1 x k3S t f := by
  rw [k3_split x k3Z idZ (by decide +kernel) (eqN_eq (by decide +kernel)) (eqN_eq (by decide +kernel))]
  have : (idZ.map (mon x)).sum = (1 + ∑ i, nog x i) * (1 + ∑ i, x i) := by
    rw [show idZ = [0, 1, 1, 2, 3, 3, 4, 4, 6, 9, 9, 10, 10, 12, 12, 18, 27, 27, 28, 28, 30, 30, 36, 36, 54, 81, 82, 84, 90, 108]
      by decide +kernel]
    simp [mon, dg, nog, Fin.prod_univ_five, Fin.sum_univ_five]; ring
  rw [this]

theorem one1_sum (x : Fin 5 → R) (f : ℕ → R) : sum1 x one1 0 f = f 0 := by simp [sum1_eq, one1, En.val, En.t, mon, dg]
/-- Level 3, rows `t < 56`, column 0: the idle factor and the next special vertex. -/
theorem opR3 (x : Fin 5 → R) (D : St R) {t : ℕ} (ht : t < 56) : op x blR D 3 t 0 =
    (1 + ∑ i, x i) ^ 2 * D 3 t 0 + sum1 x k3S t fun t' => D 3 t' 0 := by
  have : op x blR D 3 t 0 = sum1 x k3R t (fun a' => sum1 x one1 0 fun b' => D 3 a' b') + 0 := rfl
  rw [this, add_zero, k3R_eq, ite_eq_left ht]
  simp only [one1_sum]
theorem opZ3 (x : Fin 5 → R) (D : St R) {t : ℕ} (ht : t < 56) : op x blZ D 3 t 0 =
    (1 + ∑ i, nog x i) * (1 + ∑ i, x i) * D 3 t 0 + sum1 x k3S t fun t' => D 3 t' 0 := by
  have : op x blZ D 3 t 0 = sum1 x k3Z t (fun a' => sum1 x one1 0 fun b' => D 3 a' b') + 0 := rfl
  rw [this, add_zero, k3Z_eq, ite_eq_left ht]
  simp only [one1_sum]

/-! ## The empty list -/

/-- The variables `y` in the places 0, 1, 2. -/
def yv (y : Fin 3 → R) : Fin 5 → R := ![y 0, y 1, y 2, 0, 0]
/-- The five partition sums of a labelling `par[a]` with the star of `d`, as read from the table `yR`. -/
def py (y : Fin 3 → R) (a : ℕ) (k : Fin 5) : R := sum1 (yv y) yR a fun q => if q = k then 1 else 0
def yBt : ℕ → List Tb | 0 => yB0 | 1 => yB1 | _ => yB2
/-- The amplitude of row `a` of level `L` that ends in `z_{j+1}`, last edge `y j` left out. -/
def gy (L : ℕ) (y : Fin 3 → R) (a : ℕ) (j : Fin 3) : R := sum1 (yv y) ((yBt L).getD j []) a fun _ => 1

/-- Symmetric bilinear form with `Rb p p = 2 * Rf p`. -/
def Rb (p q : Fin 5 → R) : R := p 1 * (q 0 + q 1 + q 2 + q 3) + q 1 * (p 0 + p 1 + p 2 + p 3) + p 2 * q 3 + p 3 * q 2 - p 0 * q 4 - p 4 * q 0
theorem Rb_self (p : Fin 5 → R) : Rb p p = 2 * Rf p := by simp only [Rb, Rf]; ring

theorem sum1_fin (x : Fin 5 → R) {T : Tb} (n : ℕ) (h : T.all (·.all fun e => Nat.blt e.t n) = true) (a : ℕ) (f : ℕ → R) :
    sum1 x T a f = ∑ k : Fin n, (sum1 x T a fun q => if q = k then 1 else 0) * f k := by
  have h1 := mem_row h a
  simp only [← sum1_mul]
  rw [← sum1_fsum]
  refine sum1_congr x T a fun e he => ?_
  have h2 := h1 e he
  rw [Nat.blt_eq] at h2
  rw [Finset.sum_eq_single (⟨e.t, h2⟩ : Fin n)]
  · simp
  · intro k _ hk; rw [ite_eq_right (fun e' => hk (Fin.ext e'.symm)), zero_mul]
  · simp

/-- A block between tables with the single target 0. -/
theorem op11 (x : Fin 5 → R) (A B : Tb) (hA : A.all (·.all fun e => Nat.blt e.t 1) = true) (hB : B.all (·.all fun e => Nat.blt e.t 1) = true)
    (D : St R) (a b : ℕ) : opB x ⟨1, 1, 1, A, B⟩ D a b = D 1 0 0 * ((sum1 x A a fun _ => 1) * sum1 x B b fun _ => 1) := by
  have key : ∀ (T : Tb), T.all (·.all fun e => Nat.blt e.t 1) = true → ∀ (c : ℕ) (f : ℕ → R), sum1 x T c f = (sum1 x T c fun _ => 1) * f 0 := by
    intro T hT c f
    rw [← sum1_mul]
    refine sum1_congr x T c fun e he => ?_
    have := mem_row hT c e he
    rw [Nat.blt_eq] at this
    rw [show e.t = 0 by omega, one_mul]
  change sum1 x A a (fun a' => sum1 x B b fun b' => D 1 a' b') = _
  rw [key A hA, key B hB]; ring

/-- What has to be checked for the tables of one level. -/
def okY (n : ℕ) (A : Tb) (P B : List Tb) : Bool :=
  Nat.ble A.length n && eqN n (fun a => A.getD a []) (fun a => (P.getD 0 []).getD a [] ++ ((P.getD 1 []).getD a [] ++ (P.getD 2 []).getD a []))
    && ([0, 1, 2] : List ℕ).all fun j => eqT (P.getD j []) (addc (3 ^ j) (B.getD j [])) && nc (3 ^ j) (B.getD j []) && Nat.ble (B.getD j []).length n
      && (B.getD j []).all (·.all fun e => Nat.blt e.t 1)

theorem blkY (y : Fin 3 → R) (n : ℕ) (A P0 P1 P2 B0 B1 B2 : Tb) (h : okY n A [P0, P1, P2] [B0, B1, B2] = true) (D : St R) (a b : ℕ) :
    opB (yv y) ⟨1, 1, 1, A, A⟩ D a b + (([P0, P1, P2].zipWith (fun P B => (⟨1, 1, 1, P, B⟩ : Blk)) [B0, B1, B2]).map fun B => opB (yv y) B D a b).sum =
      D 1 0 0 * Gy y (fun j => sum1 (yv y) (([B0, B1, B2] : List Tb).getD j []) a fun _ => 1)
        (fun j => sum1 (yv y) (([B0, B1, B2] : List Tb).getD j []) b fun _ => 1) := by
  simp only [okY, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, List.getD_cons_zero,
    List.getD_cons_succ, Nat.ble_eq] at h
  obtain ⟨⟨hl, hA⟩, ⟨⟨⟨p0, c0⟩, l0⟩, t0⟩, ⟨⟨⟨p1, c1⟩, l1⟩, t1⟩, ⟨⟨⟨p2, c2⟩, l2⟩, t2⟩⟩ := h
  replace p0 := eqT_eq p0; replace p1 := eqT_eq p1; replace p2 := eqT_eq p2; replace hA := eqN_eq hA
  have m0 : mon (yv y) (3 ^ 0) = y 0 := by simp [mon, dg, yv, Fin.prod_univ_five]
  have m1 : mon (yv y) (3 ^ 1) = y 1 := by simp [mon, dg, yv, Fin.prod_univ_five]
  have m2 : mon (yv y) (3 ^ 2) = y 2 := by simp [mon, dg, yv, Fin.prod_univ_five]
  have tt : ∀ (k : ℕ) (B : Tb), B.all (·.all fun e => Nat.blt e.t 1) = true → (addc k B).all (·.all fun e => Nat.blt e.t 1) = true := by
    intro k B hB
    simp only [addc, List.all_map] at hB ⊢
    refine List.all_eq_true.mpr fun r hr => ?_
    have := List.all_eq_true.mp hB r hr
    simp only [Function.comp, List.all_map]
    refine List.all_eq_true.mpr fun e he => ?_
    have := List.all_eq_true.mp this e he
    cases e <;> exact this
  have s0 : ∀ c, (sum1 (yv y) P0 c fun _ => 1) = y 0 * sum1 (yv y) B0 c fun _ => 1 := fun c => by rw [p0, sum1_addc _ c0, m0]
  have s1 : ∀ c, (sum1 (yv y) P1 c fun _ => 1) = y 1 * sum1 (yv y) B1 c fun _ => 1 := fun c => by rw [p1, sum1_addc _ c1, m1]
  have s2 : ∀ c, (sum1 (yv y) P2 c fun _ => 1) = y 2 * sum1 (yv y) B2 c fun _ => 1 := fun c => by rw [p2, sum1_addc _ c2, m2]
  have sA : ∀ c (f : ℕ → R), sum1 (yv y) A c f = sum1 (yv y) P0 c f + (sum1 (yv y) P1 c f + sum1 (yv y) P2 c f) := by
    intro c f
    by_cases hc : c < n
    · have := hA c hc
      simp only [sum1_eq]
      rw [this, List.map_append, List.map_append, List.sum_append, List.sum_append]
    · have o : ∀ (k : ℕ) (B : Tb), B.length ≤ n → (addc k B).length ≤ c := fun k B hB => by rw [addc, List.length_map]; omega
      rw [sum1_out _ (by omega), sum1_out (T := P0) _ (by rw [p0]; exact o _ _ l0), sum1_out (T := P1) _ (by rw [p1]; exact o _ _ l1),
        sum1_out (T := P2) _ (by rw [p2]; exact o _ _ l2)]; simp
  have hAt : A.all (·.all fun e => Nat.blt e.t 1) = true := by
    refine List.all_eq_true.mpr fun r hr => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    have := hA i (by omega)
    rw [← List.getD_eq_getElem _ [] hi, this]
    refine List.all_eq_true.mpr fun e he => ?_
    rcases List.mem_append.mp he with h | h
    · exact mem_row (by rw [p0]; exact tt _ _ t0) i e h
    · rcases List.mem_append.mp h with h | h
      · exact mem_row (by rw [p1]; exact tt _ _ t1) i e h
      · exact mem_row (by rw [p2]; exact tt _ _ t2) i e h
  simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [op11 _ A A hAt hAt, op11 _ P0 B0 (by rw [p0]; exact tt _ _ t0) t0, op11 _ P1 B1 (by rw [p1]; exact tt _ _ t1) t1,
    op11 _ P2 B2 (by rw [p2]; exact tt _ _ t2) t2, sA a, sA b, s0, s1, s2, s0, s1, s2]
  simp only [Gy, Fin.sum_univ_three]
  simp
  ring

theorem lvY0 (y : Fin 3 → R) (D : St R) (a b : ℕ) :
    op (yv y) blN D 0 a b = opB (yv y) ⟨0, 5, 5, yR, yR⟩ D a b + D 1 0 0 * Gy y (gy 0 y a) (gy 0 y b) := by
  have := blkY y 52 yA0 (yP0.getD 0 []) (yP0.getD 1 []) (yP0.getD 2 []) (yB0.getD 0 []) (yB0.getD 1 []) (yB0.getD 2 []) (by decide +kernel) D a b
  exact congrArg (fun r => opB (yv y) ⟨0, 5, 5, yR, yR⟩ D a b + r) this
theorem lvY1 (y : Fin 3 → R) (D : St R) (a b : ℕ) : op (yv y) blN D 1 a b = D 1 0 0 * Gy y (gy 1 y a) (gy 1 y b) := by
  have := blkY y 34 yA1 (yP1.getD 0 []) (yP1.getD 1 []) (yP1.getD 2 []) (yB1.getD 0 []) (yB1.getD 1 []) (yB1.getD 2 []) (by decide +kernel) D a b
  exact this
theorem lvY2 (y : Fin 3 → R) (D : St R) (a b : ℕ) : op (yv y) blN D 2 a b = D 1 0 0 * Gy y (gy 2 y a) (gy 2 y b) := by
  have := blkY y 18 yA2 (yP2.getD 0 []) (yP2.getD 1 []) (yP2.getD 2 []) (yB2.getD 0 []) (yB2.getD 1 []) (yB2.getD 2 []) (by decide +kernel) D a b
  exact this
/-- The values of level 3 on the empty list. -/
def g3 (y : Fin 3 → R) (t : ℕ) : R := sum1 (yv y) y3 t fun _ => 1
theorem lvY3 (y : Fin 3 → R) (D : St R) (t : ℕ) : op (yv y) blN D 3 t 0 = D 1 0 0 * g3 y t := by
  have h : op (yv y) blN D 3 t 0 = opB (yv y) ⟨1, 1, 1, y3, one1⟩ D t 0 + 0 := rfl
  rw [h, op11 _ _ _ (by decide +kernel) (by decide +kernel), one1_sum]; simp [g3]

theorem blk5 (y : Fin 3 → R) (D : St R) (a b : ℕ) :
    opB (yv y) ⟨0, 5, 5, yR, yR⟩ D a b = ∑ k : Fin 5, py y a k * ∑ q : Fin 5, py y b q * D 0 k q := by
  change sum1 (yv y) yR a (fun a' => sum1 (yv y) yR b fun b' => D 0 a' b') = _
  rw [sum1_fin _ 5 (by decide +kernel)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sum1_fin (yv y) (T := yR) 5 (by decide +kernel) b]; rfl

/-- The empty list for (I1), by level. -/
theorem iniR0 (y : Fin 3 → R) (a b : ℕ) : ini tmR y 0 a b = Rb (py y a) (py y b) - 2 * Gy y (gy 0 y a) (gy 0 y b) := by
  have h1 : (tmv tmR : St R) 1 0 0 = -2 := by simp [tmv, tmR, Num.v]
  have h2 : opB (yv y) ⟨0, 5, 5, yR, yR⟩ (tmv tmR) a b = Rb (py y a) (py y b) := by
    rw [blk5]
    have hv : ∀ k q : Fin 5, (tmv tmR : St R) 0 k q = ((![![0, 1, 0, 0, -1], ![1, 2, 1, 1, 0], ![0, 1, 0, 1, 0], ![0, 1, 1, 0, 0],
        ![-1, 0, 0, 0, 0]] : Fin 5 → Fin 5 → ℤ) k q : R) := fun k q => by
      have : ∀ k q : Fin 5, (((tmR.getD 0 []).getD k []).getD q .z).v = (![![0, 1, 0, 0, -1], ![1, 2, 1, 1, 0], ![0, 1, 0, 1, 0],
        ![0, 1, 1, 0, 0], ![-1, 0, 0, 0, 0]] : Fin 5 → Fin 5 → ℤ) k q := by decide +kernel
      simp only [tmv, this]
    simp only [hv]
    generalize py y a = p; generalize py y b = q
    simp [Fin.sum_univ_five, Rb]
    ring
  exact (lvY0 y _ a b).trans (by rw [h1, h2]; ring)
theorem iniR1 (y : Fin 3 → R) (a b : ℕ) : ini tmR y 1 a b = -2 * Gy y (gy 1 y a) (gy 1 y b) :=
  (lvY1 y _ a b).trans (by rw [show (tmv tmR : St R) 1 0 0 = -2 by simp [tmv, tmR, Num.v]])
theorem iniR2 (y : Fin 3 → R) (a b : ℕ) : ini tmR y 2 a b = -2 * Gy y (gy 2 y a) (gy 2 y b) :=
  (lvY2 y _ a b).trans (by rw [show (tmv tmR : St R) 1 0 0 = -2 by simp [tmv, tmR, Num.v]])
theorem iniR3 (y : Fin 3 → R) (t : ℕ) : ini tmR y 3 t 0 = -2 * g3 y t :=
  (lvY3 y _ t).trans (by rw [show (tmv tmR : St R) 1 0 0 = -2 by simp [tmv, tmR, Num.v]])
/-- The empty list for (I2), by level. -/
theorem iniZ0 (y : Fin 3 → R) (a b : ℕ) : ini tmZ y 0 a b = Zf (py y a) * py y b 1 - Gy y (gy 0 y a) (gy 0 y b) := by
  have h1 : (tmv tmZ : St R) 1 0 0 = -1 := by simp [tmv, tmZ, Num.v]
  have h2 : opB (yv y) ⟨0, 5, 5, yR, yR⟩ (tmv tmZ) a b = Zf (py y a) * py y b 1 := by
    rw [blk5]
    have hv : ∀ k q : Fin 5, (tmv tmZ : St R) 0 k q = (((![0, 1, 0, 0, 0] : Fin 5 → ℤ) q : ℤ) : R) := fun k q => by
      have : ∀ k q : Fin 5, (((tmZ.getD 0 []).getD k []).getD q .z).v = (![0, 1, 0, 0, 0] : Fin 5 → ℤ) q := by decide +kernel
      simp only [tmv, this]
    simp only [hv]
    generalize py y a = p; generalize py y b = q
    simp [Fin.sum_univ_five, Zf]
    ring
  exact (lvY0 y _ a b).trans (by rw [h1, h2]; ring)
theorem iniZ1 (y : Fin 3 → R) (a b : ℕ) : ini tmZ y 1 a b = -Gy y (gy 1 y a) (gy 1 y b) :=
  (lvY1 y _ a b).trans (by rw [show (tmv tmZ : St R) 1 0 0 = -1 by simp [tmv, tmZ, Num.v]]; ring)
theorem iniZ2 (y : Fin 3 → R) (a b : ℕ) : ini tmZ y 2 a b = -Gy y (gy 2 y a) (gy 2 y b) :=
  (lvY2 y _ a b).trans (by rw [show (tmv tmZ : St R) 1 0 0 = -1 by simp [tmv, tmZ, Num.v]]; ring)
theorem iniZ3 (y : Fin 3 → R) (t : ℕ) : ini tmZ y 3 t 0 = -g3 y t :=
  (lvY3 y _ t).trans (by rw [show (tmv tmZ : St R) 1 0 0 = -1 by simp [tmv, tmZ, Num.v]]; ring)

end
end CoverFour.Automaton.Formulas
