import Mathlib

/-!
# A kernel checker for polynomial identities and sums of squares

A polynomial is a list of terms `(code, coefficient)`; the exponents are the base 32 digits of the code. Products are only
taken of codes whose digits are below 16 (`gdB`), so that no carry occurs. A block of the certificate is a quadratic form
`xᵀ X x` in polynomials `x`, with `X` an integer matrix (upper rows) that is proved positive by elimination (`psd`).
-/

namespace CoverFour.Certificate

abbrev SP := List (ℕ × ℤ)

/-- The value of a monomial. -/
def mev : List ℝ → ℕ → ℝ
  | [], _ => 1
  | v :: vs, c => v ^ (c % 32) * mev vs (c / 32)

/-- The value of a polynomial. -/
def ev (u : List ℝ) : SP → ℝ
  | [] => 0
  | t :: p => (t.2 : ℝ) * mev u t.1 + ev u p

def msk : ℕ := 595056260442243600
/-- The first 12 digits of the code are below 16. -/
def gdB (c : ℕ) : Bool := Nat.beq (Nat.land c msk) 0
def goodB : SP → Bool
  | [] => true
  | t :: p => gdB t.1 && goodB p

def addAux (c : ℕ) (k : ℤ) (p : SP) (ih : SP → SP) : SP → SP
  | [] => (c, k) :: p
  | t :: q => bif Nat.blt c t.1 then (c, k) :: ih (t :: q) else
      bif Nat.beq c t.1 then (c, k + t.2) :: ih q else t :: addAux c k p ih q
def addP : SP → SP → SP
  | [] => fun q => q
  | t :: p => addAux t.1 t.2 p (addP p)
def smul (k : ℤ) : SP → SP
  | [] => []
  | t :: p => (t.1, k * t.2) :: smul k p
def shift (c : ℕ) (k : ℤ) : SP → SP
  | [] => []
  | t :: p => (c + t.1, k * t.2) :: shift c k p
def mulP : SP → SP → SP
  | [] => fun _ => []
  | t :: p => fun q => addP (shift t.1 t.2 q) (mulP p q)

lemma ev_addAux (u : List ℝ) (c : ℕ) (k : ℤ) (p : SP) (ih : SP → SP) (h : ∀ q, ev u (ih q) = ev u p + ev u q) (q : SP) :
    ev u (addAux c k p ih q) = k * mev u c + ev u p + ev u q := by
  induction q with
  | nil => simp [addAux, ev]
  | cons t q hq =>
    simp only [addAux]
    cases h1 : Nat.blt c t.1
    · cases h2 : Nat.beq c t.1
      · simp only [Bool.cond_false, ev, hq]; ring
      · have e := Nat.eq_of_beq_eq_true h2
        simp only [Bool.cond_false, Bool.cond_true, ev, h, e]; push_cast; ring
    · simp only [Bool.cond_true, ev, h]; ring

lemma ev_addP (u : List ℝ) (p q : SP) : ev u (addP p q) = ev u p + ev u q := by
  induction p generalizing q with
  | nil => simp [addP, ev]
  | cons t p ih => simp only [addP, ev_addAux u _ _ _ _ ih, ev]

lemma ev_smul (u : List ℝ) (k : ℤ) (p : SP) : ev u (smul k p) = k * ev u p := by
  induction p with
  | nil => simp [smul, ev]
  | cons t p ih => simp only [smul, ev, ih]; push_cast; ring

/-- All digits (as many as there are values) are below 16. -/
def Gd : List ℝ → ℕ → Prop
  | [], _ => True
  | _ :: vs, c => c % 32 < 16 ∧ Gd vs (c / 32)

lemma mev_add (u : List ℝ) : ∀ a b, Gd u a → Gd u b → mev u (a + b) = mev u a * mev u b := by
  induction u with
  | nil => intro a b _ _; simp [mev]
  | cons v vs ih =>
    intro a b ha hb
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    have e1 : (a + b) % 32 = a % 32 + b % 32 := by omega
    have e2 : (a + b) / 32 = a / 32 + b / 32 := by omega
    simp only [mev, e1, e2, ih _ _ ha2 hb2, pow_add]; ring

def mk : ℕ → ℕ
  | 0 => 0
  | n + 1 => 16 + 32 * mk n

lemma dig (c m : ℕ) (h : Nat.land c (16 + 32 * m) = 0) : c % 32 < 16 ∧ Nat.land (c / 32) m = 0 := by
  have h' : c &&& (16 + 32 * m) = 0 := h
  constructor
  · have h1 : (c &&& (16 + 32 * m)) % 2 ^ 5 = 0 := by rw [h', Nat.zero_mod]
    rw [Nat.and_mod_two_pow] at h1
    have e : (16 + 32 * m) % 2 ^ 5 = 16 := by omega
    rw [e] at h1
    have h2 : c % 2 ^ 5 < 32 := Nat.mod_lt _ (by norm_num)
    have key : ∀ x < 32, x &&& 16 = 0 → x < 16 := by decide
    exact key _ h2 h1
  · have h1 : (c &&& (16 + 32 * m)) / 2 ^ 5 = 0 := by rw [h', Nat.zero_div]
    rw [Nat.and_div_two_pow] at h1
    have e : (16 + 32 * m) / 2 ^ 5 = m := by omega
    rw [e] at h1
    exact h1

lemma Gd_of_land : ∀ (n : ℕ) (u : List ℝ), u.length ≤ n → ∀ c, Nat.land c (mk n) = 0 → Gd u c := by
  intro n
  induction n with
  | zero =>
    intro u hu c _
    have : u = [] := by simpa using hu
    subst this; trivial
  | succ n ih =>
    intro u hu c hc
    cases u with
    | nil => trivial
    | cons v vs =>
      have := dig c (mk n) hc
      exact ⟨this.1, ih vs (by simpa using hu) _ this.2⟩

lemma Gd_of_gdB {u : List ℝ} (hu : u.length ≤ 12) {c : ℕ} (h : gdB c = true) : Gd u c :=
  Gd_of_land 12 u hu c (by simpa [gdB, msk, mk] using Nat.eq_of_beq_eq_true h)

def Good (u : List ℝ) (p : SP) : Prop := ∀ t ∈ p, Gd u t.1

lemma good_of_goodB {u : List ℝ} (hu : u.length ≤ 12) : ∀ p : SP, goodB p = true → Good u p := by
  intro p
  induction p with
  | nil => intro _ t ht; simp at ht
  | cons s p ih =>
    intro h t ht
    simp only [goodB, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ht with rfl | ht
    · exact Gd_of_gdB hu h.1
    · exact ih h.2 t ht

lemma good_addP {u : List ℝ} (p q : SP) (hp : Good u p) (hq : Good u q) : Good u (addP p q) := by
  induction p generalizing q with
  | nil => simpa [addP] using hq
  | cons s p ih =>
    have hp' : Good u p := fun t ht => hp t (List.mem_cons_of_mem _ ht)
    have hs : Gd u s.1 := hp s List.mem_cons_self
    simp only [addP]
    induction q with
    | nil => intro t ht; exact hp t (by simpa [addAux] using ht)
    | cons r q hq' =>
      have hr : Gd u r.1 := hq r List.mem_cons_self
      have hq2 : Good u q := fun t ht => hq t (List.mem_cons_of_mem _ ht)
      simp only [addAux]
      cases Nat.blt s.1 r.1
      · cases Nat.beq s.1 r.1
        · intro t ht
          rcases List.mem_cons.1 ht with rfl | ht
          · exact hr
          · exact hq' hq2 t ht
        · intro t ht
          rcases List.mem_cons.1 ht with rfl | ht
          · exact hs
          · exact ih q hp' hq2 t ht
      · intro t ht
        rcases List.mem_cons.1 ht with rfl | ht
        · exact hs
        · exact ih _ hp' hq t ht

lemma good_smul {u : List ℝ} (k : ℤ) (p : SP) (hp : Good u p) : Good u (smul k p) := by
  induction p with
  | nil => simpa [smul] using hp
  | cons s p ih =>
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact hp s List.mem_cons_self
    · exact ih (fun t ht => hp t (List.mem_cons_of_mem _ ht)) t ht

lemma ev_shift (u : List ℝ) (c : ℕ) (k : ℤ) (hc : Gd u c) (q : SP) (hq : Good u q) :
    ev u (shift c k q) = k * mev u c * ev u q := by
  induction q with
  | nil => simp [shift, ev]
  | cons s q ih =>
    simp only [shift, ev, ih (fun t ht => hq t (List.mem_cons_of_mem _ ht)),
      mev_add u _ _ hc (hq s List.mem_cons_self)]
    push_cast; ring

lemma ev_mulP (u : List ℝ) (p q : SP) (hp : Good u p) (hq : Good u q) : ev u (mulP p q) = ev u p * ev u q := by
  induction p with
  | nil => simp [mulP, ev]
  | cons s p ih =>
    simp only [mulP, ev_addP, ev_shift u _ _ (hp s List.mem_cons_self) q hq,
      ih (fun t ht => hp t (List.mem_cons_of_mem _ ht)), ev]
    ring

def zeroB : SP → Bool
  | [] => true
  | t :: p => (match t.2 with | .ofNat n => Nat.beq n 0 | .negSucc _ => false) && zeroB p

lemma ev_zero (u : List ℝ) (p : SP) (h : zeroB p = true) : ev u p = 0 := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨c, k⟩ := t
    simp only [zeroB, Bool.and_eq_true] at h
    have hk : k = 0 := by
      cases k with
      | ofNat n => have := Nat.eq_of_beq_eq_true h.1; simp [this]
      | negSucc n => simp at h
    simp [ev, ih h.2, hk]

/-! ## Balanced sums -/

def pairs : List SP → List SP
  | [] => []
  | [a] => [a]
  | a :: b :: l => addP a b :: pairs l
def sumL : List SP → SP
  | [] => []
  | a :: l => addP a (sumL l)
def sumT : ℕ → List SP → SP
  | 0, l => sumL l
  | n + 1, l => sumT n (pairs l)

lemma ev_sumL (u : List ℝ) (l : List SP) : ev u (sumL l) = (l.map (ev u)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [sumL, ev_addP, ih]

lemma ev_pairs (u : List ℝ) : ∀ l : List SP, ((pairs l).map (ev u)).sum = (l.map (ev u)).sum
  | [] => rfl
  | [a] => rfl
  | a :: b :: l => by simp [pairs, ev_addP, ev_pairs u l, add_assoc]

lemma ev_sumT (u : List ℝ) (n : ℕ) (l : List SP) : ev u (sumT n l) = (l.map (ev u)).sum := by
  induction n generalizing l with
  | zero => exact ev_sumL u l
  | succ n ih => rw [sumT, ih, ev_pairs]

/-! ## Quadratic forms, given by the upper rows of a symmetric matrix -/

def lin : List ℤ → List ℝ → ℝ
  | a :: r, x :: xs => a * x + lin r xs
  | _, _ => 0
def qf : List (List ℤ) → List ℝ → ℝ
  | (a :: r) :: rest, x :: xs => a * x ^ 2 + 2 * x * lin r xs + qf rest xs
  | _, _ => 0
def linP : List ℤ → List SP → SP
  | a :: r, p :: ps => addP (smul a p) (linP r ps)
  | _, _ => []
def qfP : List (List ℤ) → List SP → SP
  | (a :: r) :: rest, p :: ps => addP (mulP p (addP (smul a p) (smul 2 (linP r ps)))) (qfP rest ps)
  | _, _ => []

lemma good_linP {u : List ℝ} : ∀ (r : List ℤ) (ps : List SP), (∀ p ∈ ps, Good u p) → Good u (linP r ps)
  | [], _, _ => by intro t ht; simp [linP] at ht
  | _ :: _, [], _ => by intro t ht; simp [linP] at ht
  | a :: r, p :: ps, h => by
    simp only [linP]
    exact good_addP _ _ (good_smul _ _ (h p List.mem_cons_self))
      (good_linP r ps fun q hq => h q (List.mem_cons_of_mem _ hq))

lemma ev_linP (u : List ℝ) : ∀ (r : List ℤ) (ps : List SP), ev u (linP r ps) = lin r (ps.map (ev u))
  | [], _ => by simp [linP, lin, ev]
  | _ :: _, [] => by simp [linP, lin, ev]
  | a :: r, p :: ps => by simp [linP, lin, ev_addP, ev_smul, ev_linP u r ps]

lemma ev_qfP (u : List ℝ) : ∀ (X : List (List ℤ)) (ps : List SP), (∀ p ∈ ps, Good u p) →
    ev u (qfP X ps) = qf X (ps.map (ev u))
  | [], _, _ => by simp [qfP, qf, ev]
  | [] :: _, _, _ => by simp [qfP, qf, ev]
  | (_ :: _) :: _, [], _ => by simp [qfP, qf, ev]
  | (a :: r) :: rest, p :: ps, h => by
    have hp := h p List.mem_cons_self
    have hps : ∀ q ∈ ps, Good u q := fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [qfP, List.map_cons, qf, ev_addP]
    rw [ev_mulP u _ _ hp (good_addP _ _ (good_smul _ _ hp) (good_smul _ _ (good_linP r ps hps))), ev_qfP u rest ps hps]
    simp only [ev_addP, ev_smul, ev_linP]; push_cast; ring

/-- `(a s - c r) / g`, entry by entry; `none` if a division is not exact or the lengths differ. -/
def elimRow (g a c : ℤ) : List ℤ → List ℤ → Option (List ℤ)
  | [], [] => some []
  | m :: s, r :: rs =>
    let z := a * m - c * r
    let w := z / g
    if w * g = z then (match elimRow g a c s rs with | some l => some (w :: l) | none => none) else none
  | _, _ => none
def elim (g a : ℤ) : List (List ℤ) → List ℤ → Option (List (List ℤ))
  | [], [] => some []
  | s :: rest, c :: rs =>
    match elimRow g a c s (c :: rs), elim g a rest rs with
    | some l, some L => some (l :: L)
    | _, _ => none
  | _, _ => none
/-- Elimination with exact division by the pivot before; all pivots are positive. -/
def psd : ℕ → ℤ → List (List ℤ) → Bool
  | _, _, [] => true
  | n + 1, g, (a :: r) :: rest => decide (0 < a) && (match elim g a rest r with | some L => psd n a L | none => false)
  | _, _, _ => false

lemma elimRow_sound (g a c : ℤ) : ∀ (s rs l : List ℤ), elimRow g a c s rs = some l → ∀ xs,
    (g : ℝ) * lin l xs = a * lin s xs - c * lin rs xs := by
  intro s
  induction s with
  | nil =>
    intro rs l h xs
    cases rs with
    | nil => simp only [elimRow, Option.some.injEq] at h; subst h; cases xs <;> simp [lin]
    | cons => simp [elimRow] at h
  | cons m s ih =>
    intro rs l h xs
    cases rs with
    | nil => simp [elimRow] at h
    | cons r rs =>
      simp only [elimRow] at h
      split_ifs at h with hz
      cases he : elimRow g a c s rs with
      | none => simp [he] at h
      | some l' =>
        simp only [he, Option.some.injEq] at h
        subst h
        cases xs with
        | nil => simp [lin]
        | cons x xs =>
          have h1 := ih rs l' he xs
          have h2 : (((a * m - c * r) / g : ℤ) : ℝ) * g = a * m - c * r := by exact_mod_cast hz
          simp only [lin]
          linear_combination h1 + x * h2

lemma elimRow_cons {g a c : ℤ} {s rs l : List ℤ} {r : ℤ} (h : elimRow g a c s (r :: rs) = some l) :
    ∃ m s' w l', s = m :: s' ∧ l = w :: l' ∧ w * g = a * m - c * r ∧ elimRow g a c s' rs = some l' := by
  cases s with
  | nil => simp [elimRow] at h
  | cons m s =>
    simp only [elimRow] at h
    split_ifs at h with hz
    cases he : elimRow g a c s rs with
    | none => simp [he] at h
    | some l' =>
      simp only [he, Option.some.injEq] at h
      exact ⟨m, s, _, l', rfl, h.symm, hz, he⟩

lemma elim_sound (g a : ℤ) : ∀ (rest : List (List ℤ)) (r : List ℤ) (L : List (List ℤ)), elim g a rest r = some L → ∀ xs,
    (g : ℝ) * qf L xs = a * qf rest xs - lin r xs ^ 2 := by
  intro rest
  induction rest with
  | nil =>
    intro r L h xs
    cases r with
    | nil => simp only [elim, Option.some.injEq] at h; subst h; cases xs <;> simp [qf, lin]
    | cons => simp [elim] at h
  | cons s rest ih =>
    intro r L h xs
    cases r with
    | nil => simp [elim] at h
    | cons c rs =>
      simp only [elim] at h
      cases h1 : elimRow g a c s (c :: rs) with
      | none => simp [h1] at h
      | some l =>
        cases h2 : elim g a rest rs with
        | none => simp [h1, h2] at h
        | some L' =>
          simp only [h1, h2, Option.some.injEq] at h
          subst h
          obtain ⟨m, s', w, l', rfl, rfl, hw, hl⟩ := elimRow_cons h1
          cases xs with
          | nil => simp [qf, lin]
          | cons x xs =>
            have e1 := ih rs L' h2 xs
            have e2 := elimRow_sound g a c s' rs l' hl xs
            have e3 : (w : ℝ) * g = a * m - c * c := by exact_mod_cast hw
            simp only [qf, lin]
            linear_combination e1 + 2 * x * e2 + x ^ 2 * e3

lemma psd_sound : ∀ (n : ℕ) (g : ℤ) (X : List (List ℤ)), 0 < g → psd n g X = true → ∀ xs, 0 ≤ qf X xs := by
  intro n
  induction n with
  | zero =>
    intro g X _ h xs
    cases X with
    | nil => simp [qf]
    | cons => simp [psd] at h
  | succ n ih =>
    intro g X hg h xs
    cases X with
    | nil => simp [qf]
    | cons row rest =>
      cases row with
      | nil => simp [psd] at h
      | cons a r =>
        simp only [psd, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨ha, h⟩ := h
        cases he : elim g a rest r with
        | none => simp [he] at h
        | some L =>
          simp only [he] at h
          cases xs with
          | nil => simp [qf]
          | cons x xs =>
            have e := elim_sound g a rest r L he xs
            have p := ih a L ha h xs
            have ha' : (0 : ℝ) < a := by exact_mod_cast ha
            have hg' : (0 : ℝ) < g := by exact_mod_cast hg
            simp only [qf]
            have e2 : (a : ℝ) * (a * x ^ 2 + 2 * x * lin r xs + qf rest xs)
                = (a * x + lin r xs) ^ 2 + g * qf L xs := by rw [e]; ring
            have : 0 ≤ (a : ℝ) * (a * x ^ 2 + 2 * x * lin r xs + qf rest xs) := by
              rw [e2]; exact add_nonneg (sq_nonneg _) (mul_nonneg hg'.le p)
            exact nonneg_of_mul_nonneg_right this ha'

end CoverFour.Certificate
