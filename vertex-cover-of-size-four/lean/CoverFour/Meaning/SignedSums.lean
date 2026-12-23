import CoverFour.Automaton.Functionals

/-!
# Sums over table rows as linear functionals, signed lists of monomials

`sum1` is linear in the functional; `ev m D` is the value of a list of signed terms with three codes; `bal D = true` implies `ev m D = 0`.
-/

open Finset

namespace CoverFour.Automaton
open En

section
variable {R : Type*} [CommRing R]

/-! ## Rows -/

/-- Value of a row. -/
def rowv (x : Fin 5 → R) (r : List En) (f : ℕ → R) : R := (r.map fun e => e.val x * f e.t).sum
theorem sum1_row (x : Fin 5 → R) (T : Tb) (a : ℕ) (f : ℕ → R) : sum1 x T a f = rowv x (T.getD a []) f := rfl
@[simp] theorem rowv_nil (x : Fin 5 → R) (f : ℕ → R) : rowv x [] f = 0 := rfl
@[simp] theorem rowv_cons (x : Fin 5 → R) (e : En) (r : List En) (f : ℕ → R) : rowv x (e :: r) f = e.val x * f e.t + rowv x r f := rfl
theorem rowv_append (x : Fin 5 → R) (r s : List En) (f : ℕ → R) : rowv x (r ++ s) f = rowv x r f + rowv x s f := by
  simp [rowv]
theorem rowv_add (x : Fin 5 → R) (r : List En) (f g : ℕ → R) : rowv x r (fun t => f t + g t) = rowv x r f + rowv x r g := by
  induction r with
  | nil => simp
  | cons e r ih => simp only [rowv_cons, ih]; ring
theorem rowv_mul (x : Fin 5 → R) (r : List En) (c : R) (f : ℕ → R) : rowv x r (fun t => c * f t) = c * rowv x r f := by
  induction r with
  | nil => simp
  | cons e r ih => simp only [rowv_cons, ih]; ring
theorem rowv_zero (x : Fin 5 → R) (r : List En) : rowv x r (fun _ => 0) = 0 := by simp [rowv]
theorem rowv_congr (x : Fin 5 → R) (r : List En) {f g : ℕ → R} (h : ∀ e ∈ r, f e.t = g e.t) : rowv x r f = rowv x r g := by
  unfold rowv; congr 1; exact List.map_congr_left fun e he => by rw [h e he]
theorem rowv_comm (x z : Fin 5 → R) (r s : List En) (D : ℕ → ℕ → R) :
    rowv x r (fun a => rowv z s fun b => D a b) = rowv z s fun b => rowv x r fun a => D a b := by
  induction r with
  | nil => simp [rowv_zero]
  | cons e r ih => simp only [rowv_cons, ih, rowv_add, rowv_mul]

theorem sum1_plus (x : Fin 5 → R) (T : Tb) (a : ℕ) (f g : ℕ → R) : sum1 x T a (fun t => f t + g t) = sum1 x T a f + sum1 x T a g :=
  rowv_add _ _ _ _
theorem sum1_mul (x : Fin 5 → R) (T : Tb) (a : ℕ) (c : R) (f : ℕ → R) : sum1 x T a (fun t => c * f t) = c * sum1 x T a f :=
  rowv_mul _ _ _ _
theorem sum1_zero (x : Fin 5 → R) (T : Tb) (a : ℕ) : sum1 x T a (fun _ => 0) = 0 := rowv_zero _ _
theorem sum1_congr (x : Fin 5 → R) (T : Tb) (a : ℕ) {f g : ℕ → R} (h : ∀ e ∈ T.getD a [], f e.t = g e.t) : sum1 x T a f = sum1 x T a g :=
  rowv_congr _ _ h
theorem sum1_comm (x z : Fin 5 → R) (S T : Tb) (a b : ℕ) (D : ℕ → ℕ → R) :
    sum1 x S a (fun a' => sum1 z T b fun b' => D a' b') = sum1 z T b fun b' => sum1 x S a fun a' => D a' b' := rowv_comm _ _ _ _ _
theorem sum1_lsum {ι : Type*} (x : Fin 5 → R) (T : Tb) (a : ℕ) (l : List ι) (F : ι → ℕ → R) :
    sum1 x T a (fun t => (l.map fun i => F i t).sum) = (l.map fun i => sum1 x T a (F i)).sum := by
  induction l with
  | nil => simp [sum1_zero]
  | cons i l ih => simp only [List.map_cons, List.sum_cons, sum1_plus, ih]
theorem sum1_sum {ι : Type*} (x : Fin 5 → R) (T : Tb) (a : ℕ) (s : Finset ι) (F : ι → ℕ → R) :
    sum1 x T a (fun t => ∑ i ∈ s, F i t) = ∑ i ∈ s, sum1 x T a (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sum1_zero]
  | insert i s hi ih => simp only [Finset.sum_insert hi, sum1_plus, ih]

/-- Tables on both copies. -/
def o2 (S T : Tb) (x x' : Fin 5 → R) (D : ℕ → ℕ → R) (a b : ℕ) : R := sum1 x S a fun a' => sum1 x' T b fun b' => D a' b'
theorem o2_add (S T : Tb) (x x' : Fin 5 → R) (D E : ℕ → ℕ → R) (a b : ℕ) :
    o2 S T x x' (fun a b => D a b + E a b) a b = o2 S T x x' D a b + o2 S T x x' E a b := by simp only [o2, sum1_plus]
theorem o2_mul (S T : Tb) (x x' : Fin 5 → R) (c : R) (D : ℕ → ℕ → R) (a b : ℕ) :
    o2 S T x x' (fun a b => c * D a b) a b = c * o2 S T x x' D a b := by simp only [o2, sum1_mul]
theorem o2_zero (S T : Tb) (x x' : Fin 5 → R) (a b : ℕ) : o2 S T x x' (fun _ _ => 0) a b = 0 := by simp only [o2, sum1_zero]
theorem o2_lsum {ι : Type*} (S T : Tb) (x x' : Fin 5 → R) (l : List ι) (F : ι → ℕ → ℕ → R) (a b : ℕ) :
    o2 S T x x' (fun a b => (l.map fun i => F i a b).sum) a b = (l.map fun i => o2 S T x x' (F i) a b).sum := by
  simp only [o2, sum1_lsum]
/-- A product of two one-sided functionals. -/
theorem o2_prod (S T : Tb) (x x' : Fin 5 → R) (f g : ℕ → R) (a b : ℕ) :
    o2 S T x x' (fun a b => f a * g b) a b = sum1 x S a f * sum1 x' T b g := by
  simp only [o2, sum1_mul]
  simp only [mul_comm _ (sum1 x' T b g), sum1_mul]
/-- Two pairs of tables that commute one-sidedly commute on both copies. -/
theorem o2_comm (S T S' T' : Tb) (x z z' : Fin 5 → R) (D : ℕ → ℕ → R) (a b : ℕ)
    (ha : ∀ f, sum1 z S a (fun t => sum1 x T t f) = sum1 x T a fun t => sum1 z S' t f)
    (hb : ∀ f, sum1 z' S b (fun t => sum1 x T t f) = sum1 x T b fun t => sum1 z' S' t f) :
    o2 S S z z' (o2 T T x x D) a b = o2 T T x x (o2 S' S' z z' D) a b := by
  have e1 : ∀ t t', sum1 x T t (fun a' => sum1 x T t' fun b' => D a' b') = o2 T T x x D t t' := fun _ _ => rfl
  simp only [o2]
  calc sum1 z S a (fun a' => sum1 z' S b fun b' => sum1 x T a' fun a'' => sum1 x T b' fun b'' => D a'' b'')
      = sum1 z S a (fun a' => sum1 x T a' fun a'' => sum1 z' S b fun b' => sum1 x T b' fun b'' => D a'' b'') := by
        simp only [sum1_comm z' x S T b]
    _ = sum1 x T a (fun t => sum1 z S' t fun a'' => sum1 x T b fun t' => sum1 z' S' t' fun b'' => D a'' b'') := by
        simp only [hb]; rw [ha]
    _ = _ := by simp only [sum1_comm z x S' T]

/-! ## Monomials -/

theorem mon_add (x : Fin 5 → R) {c d : ℕ} (h : ∀ i, dg (c + d) i = dg c i + dg d i) : mon x (c + d) = mon x c * mon x d := by
  simp [mon, h, pow_add, Finset.prod_mul_distrib]
theorem mon_zero (x : Fin 5 → R) : mon x 0 = 1 := by simp [mon, dg]

/-! ## Signed terms -/

/-- (minus?, three codes). -/
abbrev Tm := Bool × ℕ × ℕ × ℕ
def sg (b : Bool) : R := if b then -1 else 1
def tv (m : ℕ → ℕ → ℕ → R) (q : Tm) : R := sg q.1 * m q.2.1 q.2.2.1 q.2.2.2
def ev (m : ℕ → ℕ → ℕ → R) (D : List Tm) : R := (D.map (tv m)).sum
@[simp] theorem ev_nil (m : ℕ → ℕ → ℕ → R) : ev m [] = 0 := rfl
@[simp] theorem ev_cons (m : ℕ → ℕ → ℕ → R) (q : Tm) (D : List Tm) : ev m (q :: D) = tv m q + ev m D := rfl
theorem ev_append (m : ℕ → ℕ → ℕ → R) (D E : List Tm) : ev m (D ++ E) = ev m D + ev m E := by simp [ev]
/-- Change all signs. -/
def flp (b : Bool) (D : List Tm) : List Tm := D.map fun q => (xor b q.1, q.2)
theorem sg_xor (b c : Bool) : (sg (xor b c) : R) = sg b * sg c := by cases b <;> cases c <;> simp [sg]
theorem ev_flp (m : ℕ → ℕ → ℕ → R) (b : Bool) (D : List Tm) : ev m (flp b D) = sg b * ev m D := by
  induction D with
  | nil => simp [flp]
  | cons q D ih =>
    simp only [flp, List.map_cons, ev_cons] at ih ⊢
    rw [ih, mul_add, tv, tv]; simp only [sg_xor]; ring

/-- The positive and the negative terms are the same. -/
def bal (D E : List Tm) : Bool :=
  (((D ++ flp true E).filter fun q => !q.1).map (·.2)).isPerm (((D ++ flp true E).filter fun q => q.1).map (·.2))
theorem ev_split (m : ℕ → ℕ → ℕ → R) (D : List Tm) :
    ev m D = (((D.filter fun q => !q.1).map (·.2)).map fun q => m q.1 q.2.1 q.2.2).sum -
      (((D.filter fun q => q.1).map (·.2)).map fun q => m q.1 q.2.1 q.2.2).sum := by
  induction D with
  | nil => simp
  | cons q D ih =>
    obtain ⟨b, q⟩ := q
    cases b <;> simp [ih, tv, sg] <;> ring
theorem ev_eq (m : ℕ → ℕ → ℕ → R) {D E : List Tm} (h : bal D E = true) : ev m D = ev m E := by
  have h1 := List.isPerm_iff.mp h
  have h2 := ev_split m (D ++ flp true E)
  rw [(h1.map fun q => m q.1 q.2.1 q.2.2).sum_eq, sub_self, ev_append, ev_flp] at h2
  simp only [sg, ite_true] at h2
  linear_combination h2

/-! ## Compositions of rows -/

def En.s : En → Bool | e0 _ _ => false | e1 _ _ => true
theorem En.val_eq (x : Fin 5 → R) (e : En) : e.val x = sg e.s * mon x e.c := by cases e <;> simp [En.val, En.s, En.c, sg]

/-- First `r`, then the table `T`: codes (first, second, target). -/
def cmp (r : List En) (T : Tb) : List Tm := r.flatMap fun e => (T.getD e.t []).map fun e' => (xor e.s e'.s, e.c, e'.c, e'.t)
/-- The same with the codes in the order (second, first, target). -/
def cmp' (r : List En) (T : Tb) : List Tm := r.flatMap fun e => (T.getD e.t []).map fun e' => (xor e.s e'.s, e'.c, e.c, e'.t)
theorem ev_row1 (m : ℕ → ℕ → ℕ → R) (x z : Fin 5 → R) (f : ℕ → R) (hm : ∀ c d t, m c d t = mon x c * (mon z d * f t)) (e : En) (r : List En) :
    ev m (r.map fun e' => (xor e.s e'.s, e.c, e'.c, e'.t)) = e.val x * rowv z r f := by
  induction r with
  | nil => simp
  | cons e' r ih => simp only [List.map_cons, ev_cons, ih, rowv_cons, tv, sg_xor, hm, En.val_eq]; ring
theorem ev_row1' (m : ℕ → ℕ → ℕ → R) (x z : Fin 5 → R) (f : ℕ → R) (hm : ∀ c d t, m d c t = mon x c * (mon z d * f t)) (e : En) (r : List En) :
    ev m (r.map fun e' => (xor e.s e'.s, e'.c, e.c, e'.t)) = e.val x * rowv z r f := by
  induction r with
  | nil => simp
  | cons e' r ih => simp only [List.map_cons, ev_cons, ih, rowv_cons, tv, sg_xor, hm, En.val_eq]; ring
theorem ev_cmp (x z : Fin 5 → R) (f : ℕ → R) (r : List En) (T : Tb) :
    ev (fun c d t => mon x c * (mon z d * f t)) (cmp r T) = rowv x r fun t => sum1 z T t f := by
  induction r with
  | nil => simp [cmp]
  | cons e r ih =>
    rw [cmp, List.flatMap_cons, ev_append, ← cmp, ih, ev_row1 _ x z f (fun _ _ _ => rfl), rowv_cons]; rfl
theorem ev_cmp' (x z : Fin 5 → R) (f : ℕ → R) (r : List En) (T : Tb) :
    ev (fun d c t => mon x c * (mon z d * f t)) (cmp' r T) = rowv x r fun t => sum1 z T t f := by
  induction r with
  | nil => simp [cmp']
  | cons e r ih =>
    rw [cmp', List.flatMap_cons, ev_append, ← cmp', ih, ev_row1' _ x z f (fun _ _ _ => rfl), rowv_cons]; rfl

/-- `S` then `T` is `T` then `S'`, on the rows below `n`. -/
def comC (n : ℕ) (S T S' : Tb) : Bool := (List.range n).all fun a => bal (cmp (S.getD a []) T) (cmp' (T.getD a []) S')
theorem comC_spec {n : ℕ} {S T S' : Tb} (h : comC n S T S' = true) (x z : Fin 5 → R) (a : ℕ) (ha : a < n) (f : ℕ → R) :
    sum1 z S a (fun t => sum1 x T t f) = sum1 x T a fun t => sum1 z S' t f := by
  have h1 := List.all_eq_true.mp h a (List.mem_range.mpr ha)
  have h2 := ev_eq (fun c d t => mon z c * (mon x d * f t)) h1
  rw [ev_cmp z x f] at h2
  rw [sum1_row, h2, sum1_row, ← ev_cmp' x z f]
  congr 1
  funext c d t; ring

end

/-! ## The commutations C1 and C2 -/

theorem com1 : ((List.range 10).all fun k => comC 52 st0 (sp0.getD k []) st1) = true := by decide +kernel
theorem com2 : ((List.range 10).all fun k => comC 34 st1 (sp1.getD k []) st2) = true := by decide +kernel

section
variable {R : Type*} [CommRing R]
theorem C1 (x z : Fin 5 → R) {k a : ℕ} (hk : k < 10) (ha : a < 52) (f : ℕ → R) :
    sum1 z st0 a (fun t => sum1 x (sp0.getD k []) t f) = sum1 x (sp0.getD k []) a fun t => sum1 z st1 t f :=
  comC_spec (List.all_eq_true.mp com1 k (List.mem_range.mpr hk)) x z a ha f
theorem C2 (x z : Fin 5 → R) {k a : ℕ} (hk : k < 10) (ha : a < 34) (f : ℕ → R) :
    sum1 z st1 a (fun t => sum1 x (sp1.getD k []) t f) = sum1 x (sp1.getD k []) a fun t => sum1 z st2 t f :=
  comC_spec (List.all_eq_true.mp com2 k (List.mem_range.mpr hk)) x z a ha f
end
end CoverFour.Automaton
