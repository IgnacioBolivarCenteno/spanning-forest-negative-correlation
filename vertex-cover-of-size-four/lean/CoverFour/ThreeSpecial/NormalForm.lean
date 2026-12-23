import CoverFour.Certificate.Polynomials

/-!
# Polynomial expressions and their normal form

`PE` is a type of polynomial expressions; `nf` is a sorted list of terms (the lists `SP` of `Certificate/Polynomials.lean`, exponents = digits in base 32).
If the degree is below 16, `ev u (nf p) = den u p`. So an identity of two expressions is checked by the kernel.
-/

namespace CoverFour.ThreeSpecial
open CoverFour.Certificate

inductive PE | v (n : ℕ) | k (z : ℤ) | a (p q : PE) | m (p q : PE)

def den (u : List ℝ) : PE → ℝ
  | .v n => u.getD n 0
  | .k z => z
  | .a p q => den u p + den u q
  | .m p q => den u p * den u q
def nf : PE → SP
  | .v n => [(32 ^ n, 1)]
  | .k z => match z with | .ofNat 0 => [] | z => [(0, z)]
  | .a p q => addP (nf p) (nf q)
  | .m p q => mulP (nf p) (nf q)
def deg : PE → ℕ
  | .v _ => 1
  | .k _ => 0
  | .a p q => max (deg p) (deg q)
  | .m p q => deg p + deg q
/-- All variables are among the first `n`. -/
def vb (n : ℕ) : PE → Bool
  | .v i => Nat.blt i n
  | .k _ => true
  | .a p q => vb n p && vb n q
  | .m p q => vb n p && vb n q

/-- All digits are at most `d`. -/
def Dg (d : ℕ) : List ℝ → ℕ → Prop
  | [], _ => True
  | _ :: vs, c => c % 32 ≤ d ∧ Dg d vs (c / 32)
lemma Dg_mono {d e : ℕ} (h : d ≤ e) : ∀ (u : List ℝ) c, Dg d u c → Dg e u c
  | [], _, _ => trivial
  | _ :: vs, _, hc => ⟨hc.1.trans h, Dg_mono h vs _ hc.2⟩
lemma Dg_Gd {d : ℕ} (h : d < 16) : ∀ (u : List ℝ) c, Dg d u c → Gd u c
  | [], _, _ => trivial
  | _ :: vs, _, hc => ⟨hc.1.trans_lt h, Dg_Gd h vs _ hc.2⟩
lemma Dg_zero (d : ℕ) : ∀ (u : List ℝ), Dg d u 0
  | [] => trivial
  | _ :: vs => ⟨by simp, by simpa using Dg_zero d vs⟩
lemma Dg_add {d e : ℕ} (h : d + e < 32) : ∀ (u : List ℝ) b c, Dg d u b → Dg e u c → Dg (d + e) u (b + c)
  | [], _, _, _, _ => trivial
  | _ :: vs, b, c, hb, hc => by
    obtain ⟨h1, h2⟩ := hb
    obtain ⟨h3, h4⟩ := hc
    have e2 : (b + c) / 32 = b / 32 + c / 32 := by omega
    exact ⟨by omega, by rw [e2]; exact Dg_add h vs _ _ h2 h4⟩
lemma Dg_pow : ∀ (u : List ℝ) (n : ℕ), Dg 1 u (32 ^ n)
  | [], _ => trivial
  | _ :: vs, 0 => ⟨by norm_num, by simpa using Dg_zero 1 vs⟩
  | _ :: vs, n + 1 => ⟨by simp [pow_succ], by
      have : 32 ^ (n + 1) / 32 = 32 ^ n := by rw [pow_succ]; exact Nat.mul_div_cancel _ (by norm_num)
      rw [this]; exact Dg_pow vs n⟩
lemma mev_zero : ∀ u : List ℝ, mev u 0 = 1
  | [] => rfl
  | _ :: vs => by simp [mev, mev_zero vs]
lemma mev_pow : ∀ (u : List ℝ) (n : ℕ), n < u.length → mev u (32 ^ n) = u.getD n 0
  | [], _, h => by simp at h
  | _ :: vs, 0, _ => by simp [mev, mev_zero vs]
  | _ :: vs, n + 1, h => by
      have : 32 ^ (n + 1) / 32 = 32 ^ n := by rw [pow_succ]; exact Nat.mul_div_cancel _ (by norm_num)
      have e : 32 ^ (n + 1) % 32 = 0 := by simp [pow_succ]
      simp only [mev, this, e, pow_zero, one_mul, List.getD_cons_succ]
      exact mev_pow vs n (by simpa using h)

/-- A property of the codes passes to sums. -/
lemma all_addP {Q : ℕ → Prop} (p q : SP) (hp : ∀ t ∈ p, Q t.1) (hq : ∀ t ∈ q, Q t.1) : ∀ t ∈ addP p q, Q t.1 := by
  induction p generalizing q with
  | nil => simpa [addP] using hq
  | cons s p ih =>
    have hp' : ∀ t ∈ p, Q t.1 := fun t ht => hp t (List.mem_cons_of_mem _ ht)
    have hs : Q s.1 := hp s List.mem_cons_self
    simp only [addP]
    induction q with
    | nil => intro t ht; exact hp t (by simpa [addAux] using ht)
    | cons r q hq' =>
      have hr : Q r.1 := hq r List.mem_cons_self
      have hq2 : ∀ t ∈ q, Q t.1 := fun t ht => hq t (List.mem_cons_of_mem _ ht)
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
lemma all_shift {Q : ℕ → Prop} (c : ℕ) (z : ℤ) : ∀ q : SP, (∀ t ∈ q, Q (c + t.1)) → ∀ t ∈ shift c z q, Q t.1
  | [], _ => by simp [shift]
  | s :: q, h => by
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact h s List.mem_cons_self
    · exact all_shift c z q (fun t ht => h t (List.mem_cons_of_mem _ ht)) t ht
lemma all_mulP {Q : ℕ → Prop} : ∀ p q : SP, (∀ s ∈ p, ∀ t ∈ q, Q (s.1 + t.1)) → ∀ t ∈ mulP p q, Q t.1
  | [], q, _ => by simp [mulP]
  | s :: p, q, h => by
    simp only [mulP]
    exact all_addP _ _ (all_shift _ _ q fun t ht => h s List.mem_cons_self t ht)
      (all_mulP p q fun s' hs' t ht => h s' (List.mem_cons_of_mem _ hs') t ht)

theorem nf_spec (u : List ℝ) (n : ℕ) (hn : u.length = n) : ∀ p : PE, deg p < 16 → vb n p = true →
    ev u (nf p) = den u p ∧ ∀ t ∈ nf p, Dg (deg p) u t.1
  | .v i, _, h => by
    have : i < u.length := by simpa [vb, Nat.blt_eq, hn] using h
    refine ⟨by simp [nf, ev, den, mev_pow u i this], ?_⟩
    intro t ht
    simp only [nf, List.mem_singleton] at ht
    subst ht; exact Dg_pow u i
  | .k z, _, _ => by
    constructor
    · simp only [nf]; split <;> simp [ev, den, mev_zero]
    · intro t ht
      simp only [nf] at ht
      split at ht
      · simp at ht
      · simp only [List.mem_singleton] at ht; subst ht; exact Dg_zero _ u
  | .a p q, h, hv => by
    simp only [vb, Bool.and_eq_true] at hv
    simp only [deg] at h
    obtain ⟨h1, h2⟩ := nf_spec u n hn p (by omega) hv.1
    obtain ⟨h3, h4⟩ := nf_spec u n hn q (by omega) hv.2
    refine ⟨by simp only [nf, ev_addP, h1, h3, den], ?_⟩
    simp only [nf, deg]
    exact all_addP _ _ (fun t ht => Dg_mono (le_max_left _ _) u _ (h2 t ht)) fun t ht => Dg_mono (le_max_right _ _) u _ (h4 t ht)
  | .m p q, h, hv => by
    simp only [vb, Bool.and_eq_true] at hv
    simp only [deg] at h
    obtain ⟨h1, h2⟩ := nf_spec u n hn p (by omega) hv.1
    obtain ⟨h3, h4⟩ := nf_spec u n hn q (by omega) hv.2
    refine ⟨?_, ?_⟩
    · simp only [nf, den]
      rw [ev_mulP u _ _ (fun t ht => Dg_Gd (by omega) u _ (h2 t ht)) fun t ht => Dg_Gd (by omega) u _ (h4 t ht), h1, h3]
    · simp only [nf, deg]
      exact all_mulP _ _ fun s hs t ht => Dg_add (by omega) u _ _ (h2 s hs) (h4 t ht)

/-- The kernel check of an identity `p = q` in at most `n` variables. -/
def eqP (n : ℕ) (p q : PE) : Bool :=
  Nat.blt (deg p) 16 && Nat.blt (deg q) 16 && vb n p && vb n q && zeroB (addP (nf p) (smul (-1) (nf q)))
theorem eqP_den {n : ℕ} {p q : PE} (h : eqP n p q = true) (u : List ℝ) (hn : u.length = n) : den u p = den u q := by
  simp only [eqP, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have := ev_zero u _ h5
  rw [ev_addP, ev_smul, (nf_spec u n hn p h1 h3).1, (nf_spec u n hn q h2 h4).1] at this
  push_cast at this; linarith

end CoverFour.ThreeSpecial
