import CoverFour.Certificate.Polynomials

/-!
# Expressions, substitution, and the check of one case
-/

namespace CoverFour.Certificate

/-! ## Expressions -/

inductive Ex
  | v (i : ℕ)
  | n (k : ℕ)
  | add (a b : Ex)
  | sub (a b : Ex)
  | mul (a b : Ex)

instance : Add Ex := ⟨Ex.add⟩
instance : Sub Ex := ⟨Ex.sub⟩
instance : Mul Ex := ⟨Ex.mul⟩

/-- The value of an expression. -/
def Ex.re (u : List ℝ) : Ex → ℝ
  | .v i => u.getD i 0
  | .n k => k
  | .add a b => a.re u + b.re u
  | .sub a b => a.re u - b.re u
  | .mul a b => a.re u * b.re u

/-- The product, if there is no carry. -/
def mulC (p q : SP) : Option SP := if goodB p && goodB q then some (mulP p q) else none
def mulO : Option SP → Option SP → Option SP
  | some p, some q => mulC p q
  | _, _ => none

/-- The polynomial of an expression; the variable `i` has the code `32 ^ i`. -/
def Ex.sp : Ex → Option SP
  | .v i => some [(32 ^ i, 1)]
  | .n k => some [(0, Int.ofNat k)]
  | .add a b => match a.sp, b.sp with | some p, some q => some (addP p q) | _, _ => none
  | .sub a b => match a.sp, b.sp with | some p, some q => some (addP p (smul (-1) q)) | _, _ => none
  | .mul a b => match a.sp, b.sp with | some p, some q => mulC p q | _, _ => none

lemma ev_mulC {u : List ℝ} (hu : u.length ≤ 12) {p q r : SP} (h : mulC p q = some r) : ev u r = ev u p * ev u q := by
  unfold mulC at h
  split_ifs at h with hg
  simp only [Bool.and_eq_true] at hg
  simp only [Option.some.injEq] at h
  subst h
  exact ev_mulP u p q (good_of_goodB hu p hg.1) (good_of_goodB hu q hg.2)

lemma mev_zero (u : List ℝ) : mev u 0 = 1 := by
  induction u with
  | nil => rfl
  | cons v vs ih => simp [mev, ih]

lemma mev_var : ∀ (u : List ℝ) (i : ℕ), i < u.length → mev u (32 ^ i) = u.getD i 0 := by
  intro u
  induction u with
  | nil => intro i h; simp at h
  | cons v vs ih =>
    intro i h
    cases i with
    | zero => simp [mev, mev_zero]
    | succ i =>
      have e1 : 32 ^ (i + 1) % 32 = 0 := by rw [pow_succ]; omega
      have e2 : 32 ^ (i + 1) / 32 = 32 ^ i := by rw [pow_succ]; omega
      simp only [mev, e1, e2, pow_zero, one_mul, List.getD_cons_succ]
      exact ih i (by simpa using h)

/-- All variables are among the first `k`. -/
def Ex.bd (k : ℕ) : Ex → Bool
  | .v i => decide (i < k)
  | .n _ => true
  | .add a b => a.bd k && b.bd k
  | .sub a b => a.bd k && b.bd k
  | .mul a b => a.bd k && b.bd k

lemma ev_sp {u : List ℝ} (hu : u.length ≤ 12) : ∀ (e : Ex) (p : SP), e.bd u.length = true → e.sp = some p →
    ev u p = e.re u := by
  intro e
  induction e with
  | v i =>
    intro p hb h
    simp only [Ex.sp, Option.some.injEq] at h
    simp only [Ex.bd, decide_eq_true_eq] at hb
    subst h
    simp [ev, mev_var u i hb, Ex.re]
  | n k =>
    intro p hb h
    simp only [Ex.sp, Option.some.injEq] at h
    subst h
    simp [ev, mev_zero, Ex.re]
  | add a b iha ihb =>
    intro p hb h
    simp only [Ex.bd, Bool.and_eq_true] at hb
    simp only [Ex.sp] at h
    cases ha : a.sp with
    | none => simp [ha] at h
    | some x =>
      cases hb' : b.sp with
      | none => simp [ha, hb'] at h
      | some y =>
        simp only [ha, hb', Option.some.injEq] at h
        subst h
        simp only [ev_addP, iha x hb.1 ha, ihb y hb.2 hb', Ex.re]
  | sub a b iha ihb =>
    intro p hb h
    simp only [Ex.bd, Bool.and_eq_true] at hb
    simp only [Ex.sp] at h
    cases ha : a.sp with
    | none => simp [ha] at h
    | some x =>
      cases hb' : b.sp with
      | none => simp [ha, hb'] at h
      | some y =>
        simp only [ha, hb', Option.some.injEq] at h
        subst h
        simp only [ev_addP, ev_smul, iha x hb.1 ha, ihb y hb.2 hb', Ex.re]; push_cast; ring
  | mul a b iha ihb =>
    intro p hb h
    simp only [Ex.bd, Bool.and_eq_true] at hb
    simp only [Ex.sp] at h
    cases ha : a.sp with
    | none => simp [ha] at h
    | some x =>
      cases hb' : b.sp with
      | none => simp [ha, hb'] at h
      | some y =>
        simp only [ha, hb'] at h
        rw [ev_mulC hu h, iha x hb.1 ha, ihb y hb.2 hb', Ex.re]

/-- The check that an expression is the polynomial `p`. -/
def exOK (k : ℕ) (e : Ex) (p : SP) : Bool :=
  e.bd k && (match e.sp with | some q => zeroB (addP q (smul (-1) p)) | none => false)

lemma exOK_sound {u : List ℝ} (hu : u.length ≤ 12) {e : Ex} {p : SP} (h : exOK u.length e p = true) :
    e.re u = ev u p := by
  simp only [exOK, Bool.and_eq_true] at h
  obtain ⟨hb, h⟩ := h
  cases hs : e.sp with
  | none => simp [hs] at h
  | some q =>
    simp only [hs] at h
    have h0 := ev_zero u _ h
    rw [ev_addP, ev_smul, ev_sp hu e q hb hs] at h0
    push_cast at h0; linarith

/-! ## Substitution of polynomials for the variables -/

def powC (p : SP) : ℕ → Option SP
  | 0 => some [(0, 1)]
  | n + 1 => mulO (some p) (powC p n)

/-- The monomial with code `c` at the polynomials `ps`. -/
def monC : List SP → ℕ → Option SP
  | [], _ => some [(0, 1)]
  | p :: ps, c => bif Nat.beq (c % 32) 0 then monC ps (c / 32) else mulO (powC p (c % 32)) (monC ps (c / 32))

def subL (ps : List SP) : SP → Option (List SP)
  | [] => some []
  | t :: P => match monC ps t.1, subL ps P with
    | some q, some l => some (smul t.2 q :: l)
    | _, _ => none

lemma ev_mulO {u : List ℝ} (hu : u.length ≤ 12) {p q : Option SP} {r : SP} (h : mulO p q = some r) :
    ∃ p' q', p = some p' ∧ q = some q' ∧ ev u r = ev u p' * ev u q' := by
  cases p with
  | none => simp [mulO] at h
  | some p =>
    cases q with
    | none => simp [mulO] at h
    | some q => exact ⟨p, q, rfl, rfl, ev_mulC hu h⟩

lemma ev_one (u : List ℝ) : ev u [(0, 1)] = 1 := by simp [ev, mev_zero]

lemma ev_powC {u : List ℝ} (hu : u.length ≤ 12) (p : SP) : ∀ (n : ℕ) (r : SP), powC p n = some r →
    ev u r = ev u p ^ n := by
  intro n
  induction n with
  | zero => intro r h; simp only [powC, Option.some.injEq] at h; subst h; simp [ev_one]
  | succ n ih =>
    intro r h
    obtain ⟨p', q', e1, e2, e3⟩ := ev_mulO hu h
    simp only [Option.some.injEq] at e1
    rw [e3, ih q' e2, ← e1, pow_succ]; ring

lemma ev_monC {u : List ℝ} (hu : u.length ≤ 12) : ∀ (ps : List SP) (c : ℕ) (r : SP), monC ps c = some r →
    ev u r = mev (ps.map (ev u)) c := by
  intro ps
  induction ps with
  | nil => intro c r h; simp only [monC, Option.some.injEq] at h; subst h; simp [ev_one, mev]
  | cons p ps ih =>
    intro c r h
    simp only [monC] at h
    cases hc : Nat.beq (c % 32) 0
    · simp only [hc, Bool.cond_false] at h
      obtain ⟨p', q', e1, e2, e3⟩ := ev_mulO hu h
      rw [e3, ev_powC hu p _ _ e1, ih _ _ e2]; rfl
    · simp only [hc, Bool.cond_true] at h
      have e := Nat.eq_of_beq_eq_true hc
      rw [ih _ _ h]; simp [mev, e]

lemma ev_subL {u : List ℝ} (hu : u.length ≤ 12) (ps : List SP) : ∀ (P : SP) (l : List SP), subL ps P = some l →
    (l.map (ev u)).sum = ev (ps.map (ev u)) P := by
  intro P
  induction P with
  | nil => intro l h; simp only [subL, Option.some.injEq] at h; subst h; simp [ev]
  | cons t P ih =>
    intro l h
    simp only [subL] at h
    cases h1 : monC ps t.1 with
    | none => simp [h1] at h
    | some q =>
      cases h2 : subL ps P with
      | none => simp [h1, h2] at h
      | some l' =>
        simp only [h1, h2, Option.some.injEq] at h
        subst h
        simp only [List.map_cons, List.sum_cons, ev_smul, ih l' h2, ev_monC hu _ _ _ h1, ev]

/-! ## One case of the certificate -/

/-- A block: `s · xᵀ X x`, `x` the list of polynomials `at`. -/
structure Blk where
  s : ℕ
  at' : List SP
  X : List (List ℤ)

def goodL : List SP → Bool
  | [] => true
  | p :: l => goodB p && goodL l

lemma goodL_mem : ∀ l : List SP, goodL l = true → ∀ p ∈ l, goodB p = true
  | [], _, p, hp => by simp at hp
  | q :: l, h, p, hp => by
    simp only [goodL, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h.1
    · exact goodL_mem l h.2 p hp

def Blk.ok (b : Blk) : Bool := goodL b.at' && psd 40 1 b.X
def Blk.p (b : Blk) : SP := smul (Int.ofNat b.s) (qfP b.X b.at')

lemma Blk.nonneg {u : List ℝ} (hu : u.length ≤ 12) (b : Blk) (h : b.ok = true) : 0 ≤ ev u b.p := by
  simp only [Blk.ok, Bool.and_eq_true] at h
  rw [Blk.p, ev_smul, ev_qfP u _ _ fun p hp => good_of_goodB hu p (goodL_mem _ h.1 p hp)]
  exact mul_nonneg (by simp) (psd_sound 40 1 b.X (by norm_num) h.2 _)

def okL : List Blk → Bool
  | [] => true
  | b :: l => b.ok && okL l
def blkL : List Blk → List SP
  | [] => []
  | b :: l => b.p :: blkL l

lemma okL_nonneg {u : List ℝ} (hu : u.length ≤ 12) (l : List Blk) (h : okL l = true) :
    0 ≤ ((blkL l).map (ev u)).sum := by
  induction l with
  | nil => simp [blkL]
  | cons b l ih =>
    simp only [okL, Bool.and_eq_true] at h
    simp only [blkL, List.map_cons, List.sum_cons]
    exact add_nonneg (b.nonneg hu h.1) (ih h.2)

/-- The check: `N` times `P` at the polynomials `ps` is the sum of the blocks. -/
def check (P : SP) (ps : List SP) (N : ℕ) (bs : List Blk) : Bool :=
  Nat.blt 0 N && okL bs && (match subL ps P with
    | some l => zeroB (addP (sumT 8 (blkL bs)) (smul (Int.negSucc (N - 1)) (sumT 8 l)))
    | none => false)

theorem check_sound {P : SP} {ps : List SP} {N : ℕ} {bs : List Blk} (h : check P ps N bs = true) (u : List ℝ)
    (hu : u.length ≤ 12) : 0 ≤ ev (ps.map (ev u)) P := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨hN, hb⟩, h⟩ := h
  have hN' : 0 < N := by
    have := Nat.le_of_ble_eq_true hN; omega
  cases hs : subL ps P with
  | none => simp [hs] at h
  | some l =>
    simp only [hs] at h
    have h0 := ev_zero u _ h
    rw [ev_addP, ev_smul, ev_sumT, ev_sumT, ev_subL hu ps P l hs] at h0
    have h1 := okL_nonneg hu bs hb
    have e : ((Int.negSucc (N - 1) : ℤ) : ℝ) = -(N : ℝ) := by
      have : (Int.negSucc (N - 1) : ℤ) = -(N : ℤ) := by omega
      rw [this]; push_cast; ring
    rw [e] at h0
    have hN2 : (0 : ℝ) < N := by exact_mod_cast hN'
    have : 0 ≤ (N : ℝ) * ev (ps.map (ev u)) P := by linarith
    exact nonneg_of_mul_nonneg_right this hN2

/-- The sum of the squares of the variables in the list. -/
def sqs : List ℕ → SP
  | [] => []
  | j :: l => addP [(2 * 32 ^ j, 1)] (sqs l)

end CoverFour.Certificate
