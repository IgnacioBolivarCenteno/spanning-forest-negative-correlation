import Criterion.LargeWeights

/-!
# A test for polynomial identities, evaluated in the kernel

A polynomial expression whose value vanishes at one large integer point, relative to weighted coefficient norms, is zero.
The test is used for the coefficient of the product of the six edge weights in `Phi`, for the normal form of `Phi` and for the
quintic of the base graph.
-/

namespace KGW.PS

/-- Polynomial expressions with integer constants and variables `x_0, x_1, ...`. -/
inductive Ex where
  | con (c : ℤ)
  | var (i : ℕ)
  | add (a b : Ex)
  | mul (a b : Ex)

/-- Value in the reals. -/
noncomputable def Ex.r (v : ℕ → ℝ) : Ex → ℝ
  | .con c => (c : ℝ)
  | .var i => v i
  | .add a b => a.r v + b.r v
  | .mul a b => a.r v * b.r v

/-- Value in the integers. -/
def Ex.z (v : ℕ → ℤ) : Ex → ℤ
  | .con c => c
  | .var i => v i
  | .add a b => a.z v + b.z v
  | .mul a b => a.z v * b.z v

/-- Value with all signs made positive: a bound for the weighted sum of the absolute coefficients. -/
def Ex.n (v : ℕ → ℕ) : Ex → ℕ
  | .con c => c.natAbs
  | .var i => v i
  | .add a b => a.n v + b.n v
  | .mul a b => a.n v * b.n v

/-- Degree bound in the variable `x_i`. -/
def Ex.d (i : ℕ) : Ex → ℕ
  | .con _ => 0
  | .var j => if j = i then 1 else 0
  | .add a b => max (a.d i) (b.d i)
  | .mul a b => a.d i + b.d i

theorem Ex.n_mono (E : Ex) {v w : ℕ → ℕ} (h : ∀ i, v i ≤ w i) : E.n v ≤ E.n w := by
  induction E with
  | con c => exact le_rfl
  | var i => exact h i
  | add a b ha hb => exact Nat.add_le_add ha hb
  | mul a b ha hb => exact Nat.mul_le_mul ha hb

/-- Along one variable an expression is a polynomial of bounded degree. -/
theorem Ex.poly (E : Ex) (i : ℕ) (v : ℕ → ℝ) : ∃ P : Polynomial ℝ, P.natDegree ≤ E.d i ∧
    ∀ t, P.eval t = E.r (Function.update v i t) := by
  induction E with
  | con c => exact ⟨Polynomial.C (c:ℝ), by simp, fun t => by simp [Ex.r]⟩
  | var j =>
    by_cases h : j = i
    · subst h
      exact ⟨Polynomial.X, by simp [Ex.d], fun t => by simp [Ex.r]⟩
    · exact ⟨Polynomial.C (v j), by simp, fun t => by simp [Ex.r, h]⟩
  | add a b ha hb =>
    obtain ⟨P, hP, eP⟩ := ha
    obtain ⟨Q, hQ, eQ⟩ := hb
    refine ⟨P + Q, (Polynomial.natDegree_add_le _ _).trans (max_le_max hP hQ), fun t => ?_⟩
    simp [Ex.r, eP, eQ]
  | mul a b ha hb =>
    obtain ⟨P, hP, eP⟩ := ha
    obtain ⟨Q, hQ, eQ⟩ := hb
    refine ⟨P * Q, Polynomial.natDegree_mul_le.trans (Nat.add_le_add hP hQ), fun t => ?_⟩
    simp [Ex.r, eP, eQ]

/-- An expression of degree at most 5 in `x_i` that vanishes at `x_i = 0, ..., 5` vanishes. -/
theorem Ex.grid (E : Ex) (i : ℕ) (hd : E.d i ≤ 5) (v : ℕ → ℝ)
    (h : ∀ k : ℕ, k < 6 → E.r (Function.update v i (k:ℝ)) = 0) : E.r v = 0 := by
  obtain ⟨P, hP, eP⟩ := E.poly i v
  have h0 : P = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (f := fun k : Fin 6 => ((k:ℕ):ℝ)) P
      (fun a b hab => ?_) (fun k => ?_) ?_
    · exact Fin.ext (Nat.cast_injective hab)
    · rw [eP]; exact h k k.isLt
    · rw [Fintype.card_fin]; omega
  have := eP (v i)
  rw [Function.update_eq_self, h0] at this
  simpa using this.symm

/-- Polynomials in `n` variables, as nested coefficient lists. -/
def Po : ℕ → Type
  | 0 => ℤ
  | n+1 => List (Po n)

noncomputable def ev : (n : ℕ) → (ℕ → ℝ) → Po n → ℝ
  | 0, _, c => ((show ℤ from c) : ℝ)
  | n+1, v, l => List.foldr (fun c acc => ev n v c + v n * acc) 0 (show List (Po n) from l)

def ez : (n : ℕ) → (ℕ → ℤ) → Po n → ℤ
  | 0, _, c => c
  | n+1, v, l => List.foldr (fun c acc => ez n v c + v n * acc) 0 (show List (Po n) from l)

def nm : (n : ℕ) → (ℕ → ℕ) → Po n → ℕ
  | 0, _, c => Int.natAbs c
  | n+1, v, l => List.foldr (fun c acc => nm n v c + v n * acc) 0 (show List (Po n) from l)

theorem ev_cons (n : ℕ) (v : ℕ → ℝ) (a : Po n) (p : List (Po n)) :
    ev (n+1) v (show Po (n+1) from a :: p) = ev n v a + v n * ev (n+1) v (show Po (n+1) from p) := rfl
theorem ez_cons (n : ℕ) (v : ℕ → ℤ) (a : Po n) (p : List (Po n)) :
    ez (n+1) v (show Po (n+1) from a :: p) = ez n v a + v n * ez (n+1) v (show Po (n+1) from p) := rfl
theorem nm_cons (n : ℕ) (v : ℕ → ℕ) (a : Po n) (p : List (Po n)) :
    nm (n+1) v (show Po (n+1) from a :: p) = nm n v a + v n * nm (n+1) v (show Po (n+1) from p) := rfl

/-- `p` is a sum of `a` and `b` in all three evaluations. -/
theorem ex_add (n : ℕ) (a b : Po n) : ∃ p : Po n, (∀ v, ev n v p = ev n v a + ev n v b) ∧
    (∀ v, ez n v p = ez n v a + ez n v b) ∧ (∀ v, nm n v p ≤ nm n v a + nm n v b) := by
  induction n with
  | zero => exact ⟨Int.add a b, fun v => Int.cast_add _ _, fun v => rfl, fun v => Int.natAbs_add_le _ _⟩
  | succ n ih =>
    change List (Po n) at a b
    induction a generalizing b with
    | nil => exact ⟨b, fun v => (zero_add _).symm, fun v => (zero_add _).symm, fun v => (Nat.zero_add _).ge⟩
    | cons x a iha =>
      cases b with
      | nil => exact ⟨x :: a, fun v => (add_zero _).symm, fun v => (add_zero _).symm, fun v => le_rfl⟩
      | cons y b =>
        obtain ⟨p, p1, p2, p3⟩ := iha b
        obtain ⟨c, c1, c2, c3⟩ := ih x y
        refine ⟨c :: (show List (Po n) from p), fun v => ?_, fun v => ?_, fun v => ?_⟩
        · refine (ev_cons n v c p).trans ?_
          rw [ev_cons, ev_cons, c1, p1]; ring
        · refine (ez_cons n v c p).trans ?_
          rw [ez_cons, ez_cons, c2, p2]; ring
        · refine (nm_cons n v c p).trans_le ?_
          rw [nm_cons, nm_cons]
          have := c3 v
          have := Nat.mul_le_mul_left (v n) (p3 v)
          nlinarith

theorem ex_con (n : ℕ) (c : ℤ) : ∃ p : Po n, (∀ v, ev n v p = (c:ℝ)) ∧ (∀ v, ez n v p = c) ∧
    (∀ v, nm n v p ≤ c.natAbs) := by
  induction n with
  | zero => exact ⟨c, fun v => rfl, fun v => rfl, fun v => le_rfl⟩
  | succ n ih =>
    obtain ⟨p, p1, p2, p3⟩ := ih
    refine ⟨[p], fun v => ?_, fun v => ?_, fun v => ?_⟩
    · refine (ev_cons n v p []).trans ?_
      rw [p1]; change _ + v n * 0 = _; ring
    · refine (ez_cons n v p []).trans ?_
      rw [p2]; change _ + v n * 0 = _; ring
    · refine (nm_cons n v p []).trans_le ?_
      change _ + v n * 0 ≤ _
      have := p3 v; omega

theorem ex_mul (n : ℕ) (a b : Po n) : ∃ p : Po n, (∀ v, ev n v p = ev n v a * ev n v b) ∧
    (∀ v, ez n v p = ez n v a * ez n v b) ∧ (∀ v, nm n v p ≤ nm n v a * nm n v b) := by
  induction n with
  | zero => exact ⟨Int.mul a b, fun v => Int.cast_mul _ _, fun v => rfl, fun v => (Int.natAbs_mul _ _).le⟩
  | succ n ih =>
    change List (Po n) at a b
    have hm : ∀ (x : Po n) (b : List (Po n)), ∃ p : List (Po n),
        (∀ v, ev (n+1) v p = ev n v x * ev (n+1) v b) ∧
        (∀ v, ez (n+1) v p = ez n v x * ez (n+1) v b) ∧
        (∀ v, nm (n+1) v p ≤ nm n v x * nm (n+1) v b) := by
      intro x b
      induction b with
      | nil => exact ⟨[], fun v => (mul_zero _).symm, fun v => (mul_zero _).symm, fun v => Nat.zero_le _⟩
      | cons y b ihb =>
        obtain ⟨p, p1, p2, p3⟩ := ihb
        obtain ⟨c, c1, c2, c3⟩ := ih x y
        refine ⟨c :: p, fun v => ?_, fun v => ?_, fun v => ?_⟩
        · refine (ev_cons n v c p).trans ?_
          rw [ev_cons, c1, p1]; ring
        · refine (ez_cons n v c p).trans ?_
          rw [ez_cons, c2, p2]; ring
        · refine (nm_cons n v c p).trans_le ?_
          rw [nm_cons, Nat.mul_add]
          refine Nat.add_le_add (c3 v) ((Nat.mul_le_mul_left (v n) (p3 v)).trans (le_of_eq ?_))
          ring
    induction a with
    | nil => exact ⟨([] : List (Po n)), fun v => (zero_mul _).symm, fun v => (zero_mul _).symm,
        fun v => Nat.zero_le _⟩
    | cons x a iha =>
      obtain ⟨p, p1, p2, p3⟩ := iha
      obtain ⟨c, c1, c2, c3⟩ := hm x b
      obtain ⟨o, o1, o2, o3⟩ := ex_con n 0
      obtain ⟨s, s1, s2, s3⟩ := ex_add (n+1) c (o :: (show List (Po n) from p))
      refine ⟨s, fun v => ?_, fun v => ?_, fun v => ?_⟩
      · refine (s1 v).trans ((congrArg₂ (· + ·) (c1 v) ((ev_cons n v o p).trans (congrArg₂ (· + ·) (o1 v)
          (congrArg (v n * ·) (p1 v))))).trans ?_)
        refine Eq.trans ?_ (congrArg (· * ev (n+1) v b) (ev_cons n v x a)).symm
        push_cast; ring
      · refine (s2 v).trans ((congrArg₂ (· + ·) (c2 v) ((ez_cons n v o p).trans (congrArg₂ (· + ·) (o2 v)
          (congrArg (v n * ·) (p2 v))))).trans ?_)
        refine Eq.trans ?_ (congrArg (· * ez (n+1) v b) (ez_cons n v x a)).symm
        ring
      · refine (s3 v).trans ?_
        have e := nm_cons n v o p
        have h0 : nm n v o ≤ 0 := o3 v
        rw [e, nm_cons, Nat.add_mul]
        refine Nat.add_le_add (c3 v) ?_
        have := Nat.mul_le_mul_left (v n) (p3 v)
        calc nm n v o + v n * nm (n+1) v p ≤ 0 + v n * (nm (n+1) v a * nm (n+1) v b) :=
              Nat.add_le_add h0 this
          _ = _ := by ring

theorem ex_var (n i : ℕ) (hi : i < n) : ∃ p : Po n, (∀ v, ev n v p = v i) ∧ (∀ v, ez n v p = v i) ∧
    (∀ v, nm n v p ≤ v i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨o, o1, o2, o3⟩ := ex_con n 0
    obtain ⟨u, u1, u2, u3⟩ := ex_con n 1
    by_cases h : i = n
    · subst h
      refine ⟨[o, u], fun v => ?_, fun v => ?_, fun v => ?_⟩
      · refine (ev_cons i v o [u]).trans ?_
        rw [ev_cons, o1, u1]; change _ + v i * (_ + v i * 0) = _; push_cast; ring
      · refine (ez_cons i v o [u]).trans ?_
        rw [ez_cons, o2, u2]; change _ + v i * (_ + v i * 0) = _; ring
      · refine (nm_cons i v o [u]).trans_le ?_
        rw [nm_cons]; change _ + v i * (_ + v i * 0) ≤ _
        have h1 : nm i v o ≤ 0 := o3 v
        have h2 : nm i v u ≤ 1 := u3 v
        have := Nat.mul_le_mul_left (v i) h2
        rw [Nat.mul_zero, Nat.add_zero]; omega
    · obtain ⟨p, p1, p2, p3⟩ := ih (by omega)
      refine ⟨[p], fun v => ?_, fun v => ?_, fun v => ?_⟩
      · refine (ev_cons n v p []).trans ?_
        rw [p1]; change _ + v n * 0 = _; ring
      · refine (ez_cons n v p []).trans ?_
        rw [p2]; change _ + v n * 0 = _; ring
      · refine (nm_cons n v p []).trans_le ?_
        change _ + v n * 0 ≤ _
        have := p3 v; omega

/-- Expansion of an expression in the first `n` variables; the others are the constants `k`. -/
theorem Ex.den (n : ℕ) (k : ℕ → ℕ) (E : Ex) : ∃ p : Po n,
    (∀ v : ℕ → ℝ, (∀ i, n ≤ i → v i = (k i : ℝ)) → ev n v p = E.r v) ∧
    (∀ v : ℕ → ℤ, (∀ i, n ≤ i → v i = (k i : ℤ)) → ez n v p = E.z v) ∧
    (∀ v : ℕ → ℕ, (∀ i, n ≤ i → v i = k i) → nm n v p ≤ E.n v) := by
  induction E with
  | con c =>
    obtain ⟨p, p1, p2, p3⟩ := ex_con n c
    exact ⟨p, fun v _ => p1 v, fun v _ => p2 v, fun v _ => p3 v⟩
  | var i =>
    by_cases h : i < n
    · obtain ⟨p, p1, p2, p3⟩ := ex_var n i h
      exact ⟨p, fun v _ => p1 v, fun v _ => p2 v, fun v _ => p3 v⟩
    · obtain ⟨p, p1, p2, p3⟩ := ex_con n (k i : ℤ)
      refine ⟨p, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩
      · rw [p1]; simp [Ex.r, hv i (by omega)]
      · rw [p2]; simp [Ex.z, hv i (by omega)]
      · refine (p3 v).trans ?_; simp [Ex.n, hv i (by omega)]
  | add a b ha hb =>
    obtain ⟨p, p1, p2, p3⟩ := ha
    obtain ⟨s, s1, s2, s3⟩ := hb
    obtain ⟨t, t1, t2, t3⟩ := ex_add n p s
    exact ⟨t, fun v hv => by rw [t1, p1 v hv, s1 v hv]; rfl, fun v hv => by rw [t2, p2 v hv, s2 v hv]; rfl,
      fun v hv => (t3 v).trans (Nat.add_le_add (p3 v hv) (s3 v hv))⟩
  | mul a b ha hb =>
    obtain ⟨p, p1, p2, p3⟩ := ha
    obtain ⟨s, s1, s2, s3⟩ := hb
    obtain ⟨t, t1, t2, t3⟩ := ex_mul n p s
    exact ⟨t, fun v hv => by rw [t1, p1 v hv, s1 v hv]; rfl, fun v hv => by rw [t2, p2 v hv, s2 v hv]; rfl,
      fun v hv => (t3 v).trans (Nat.mul_le_mul (p3 v hv) (s3 v hv))⟩

theorem ez_le_nm (n : ℕ) (a : ℕ → ℕ) (p : Po n) : (ez n (fun i => (a i : ℤ)) p).natAbs ≤ nm n a p := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    change List (Po n) at p
    induction p with
    | nil => exact le_rfl
    | cons x p ihp =>
      rw [ez_cons, nm_cons]
      refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add (ih x) ?_)
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul_left _ ihp

/-- `a` with the entries from `j` on replaced by 1. -/
def tr (a : ℕ → ℕ) (j i : ℕ) : ℕ := if i < j then a i else 1

/-- A polynomial that vanishes at a point whose coordinates grow faster than its weighted norms is
zero. -/
theorem kron (n : ℕ) (a : ℕ → ℕ) (p : Po n) (hb : ∀ j, j < n → nm n (tr a j) p < a j)
    (h0 : ez n (fun i => (a i : ℤ)) p = 0) (v : ℕ → ℝ) : ev n v p = 0 := by
  induction n with
  | zero =>
    have h1 : (show ℤ from p) = 0 := h0
    change ((show ℤ from p) : ℝ) = 0
    rw [h1]; exact Int.cast_zero
  | succ n ih =>
    change List (Po n) at p
    have hloc : ∀ (m : ℕ) (b c : ℕ → ℕ) (q : Po m), (∀ i, i < m → b i = c i) → nm m b q = nm m c q := by
      intro m
      induction m with
      | zero => intro b c q _; rfl
      | succ m ihm =>
        intro b c q hbc
        change List (Po m) at q
        induction q with
        | nil => rfl
        | cons x q ihq =>
          rw [nm_cons, nm_cons, ihq, hbc m (by omega), ihm b c x (fun i hi => hbc i (by omega))]
    induction p with
    | nil => rfl
    | cons x p ihp =>
      have e1 := ez_cons n (fun i => (a i : ℤ)) x p
      have hxp : ∀ j, j < n+1 → nm n (tr a j) x < a j ∧ nm (n+1) (tr a j) p < a j := by
        intro j hj
        have h1 := hb j hj
        rw [nm_cons] at h1
        have h2 : tr a j n = 1 := by unfold tr; rw [if_neg (by omega)]
        rw [h2, Nat.one_mul] at h1
        exact ⟨lt_of_le_of_lt (Nat.le_add_right _ _) h1, lt_of_le_of_lt (Nat.le_add_left _ _) h1⟩
      have hx : ez n (fun i => (a i : ℤ)) x = 0 := by
        have h1 := (hxp n (by omega)).1
        rw [hloc n (tr a n) a x (fun i hi => by unfold tr; rw [if_pos hi])] at h1
        have h2 := (ez_le_nm n a x).trans_lt h1
        have h3 : (a n : ℤ) ∣ ez n (fun i => (a i : ℤ)) x := by
          refine ⟨-ez (n+1) (fun i => (a i : ℤ)) p, ?_⟩
          have h4 := h0
          rw [e1] at h4
          linarith
        exact Int.eq_zero_of_abs_lt_dvd h3 (by rw [Int.abs_eq_natAbs]; exact_mod_cast h2)
      have hp : ez (n+1) (fun i => (a i : ℤ)) p = 0 := by
        have h4 := h0
        rw [e1, hx, zero_add] at h4
        have h5 : (a n : ℤ) ≠ 0 := by
          have := (hxp n (by omega)).1
          exact_mod_cast (show a n ≠ 0 by omega)
        exact (mul_eq_zero.1 h4).resolve_left h5
      rw [ev_cons, ih x (fun j hj => (hxp j (by omega)).1) hx, ihp (fun j hj => (hxp j hj).2) hp]
      ring

/-- The test: expansion variables `x_0, ..., x_{n-1}`, the others fixed at natural numbers. -/
theorem Ex.test (n : ℕ) (E : Ex) (a : ℕ → ℕ) (hb : ∀ j, j < n → E.n (fun i => if i < n then tr a j i else a i) < a j)
    (h0 : E.z (fun i => (a i : ℤ)) = 0) (v : ℕ → ℝ) (hv : ∀ i, n ≤ i → v i = (a i : ℝ)) :
    E.r v = 0 := by
  obtain ⟨p, p1, p2, p3⟩ := E.den n a
  rw [← p1 v hv]
  have hloc : ∀ (m : ℕ) (b c : ℕ → ℕ) (q : Po m), (∀ i, i < m → b i = c i) → nm m b q = nm m c q := by
    intro m
    induction m with
    | zero => intro b c q _; rfl
    | succ m ihm =>
      intro b c q hbc
      change List (Po m) at q
      induction q with
      | nil => rfl
      | cons x q ihq =>
        rw [nm_cons, nm_cons, ihq, hbc m (by omega), ihm b c x (fun i hi => hbc i (by omega))]
  refine kron n a p (fun j hj => ?_) ?_ v
  · refine lt_of_le_of_lt ?_ (hb j hj)
    rw [hloc n (tr a j) (fun i => if i < n then tr a j i else a i) p (fun i hi => (if_pos hi).symm)]
    exact p3 _ (fun i hi => if_neg (by omega))
  · rw [p2 _ (fun i _ => rfl)]; exact h0

end KGW.PS
