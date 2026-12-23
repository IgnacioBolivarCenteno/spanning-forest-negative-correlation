import CoverFour.Automaton.Functionals

/-!
# From numbers to values

`Rel` relates a number of the machine to an element of the ring: both are images of the same formal sum of
(monomial, pivot) with bounded coefficients. Two related pairs with equal numbers have equal ring elements (`Rel.eq`).
-/

open Finset

namespace CoverFour.Automaton
open En

theorem mp_eq {α β : Type} (f : α → β) (l : List α) : mp f l = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (f a :: ·) ih
theorem fld_eq {α β : Type} (f : α → β → β) (b : β) (l : List α) : fld f b l = l.foldr f b := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (f a) ih
theorem nth_eq {α : Type} (d : α) (l : List α) (n : ℕ) : nth d l n = l.getD n d := by
  induction l generalizing n with
  | nil => simp [nth]
  | cons a l ih => cases n with
    | zero => simp [nth]
    | succ n => simpa [nth] using ih n

@[simp] theorem v_z : Num.v .z = 0 := rfl
@[simp] theorem v_p (a b : ℕ) : Num.v (.p a b) = a - b := rfl
theorem ladd_v (x y : Num) : (ladd x y).v = x.v + y.v := by
  cases x <;> cases y <;> simp [ladd]
  ring
theorem lshl_v (s : ℕ) (x : Num) : (lshl s x).v = 2 ^ s * x.v := by
  cases x <;> simp [lshl, Nat.shiftLeft_eq]
  ring
theorem lneg_v (s : ℕ) (x : Num) : (lneg s x).v = -(2 ^ s * x.v) := by
  cases x <;> simp [lneg, Nat.shiftLeft_eq]
  ring
theorem lsm_v (c : ℕ) (x : Num) : (lsm c x).v = ((c : ℤ) - 512) * x.v := by
  cases x with
  | z => simp [lsm]
  | p a b =>
    by_cases h : 512 ≤ c
    · have : Nat.ble 512 c = true := Nat.ble_eq.mpr h
      simp only [lsm, this, Bool.cond_true, v_p, Nat.mul_eq, Nat.sub_eq, Nat.cast_mul, Nat.cast_sub h]; push_cast; ring
    · have h2 : Nat.ble 512 c = false := by rw [← Bool.not_eq_true, Nat.ble_eq]; exact h
      simp only [lsm, h2, Bool.cond_false, v_p, Nat.mul_eq, Nat.sub_eq, Nat.cast_mul, Nat.cast_sub (not_le.mp h).le]; push_cast; ring
theorem leq_v {x y : Num} (h : leq x y = true) : x.v = y.v := by
  cases x <;> cases y <;> simp [leq] at h ⊢ <;> omega
theorem ladd_z (x : Num) : ladd x .z = x := by cases x <;> rfl
theorem z_ladd (x : Num) : ladd .z x = x := rfl

/-! ## The formal sums -/

abbrev Fo := ((Fin 5 → ℕ) × ℕ) →₀ ℤ
def cd (e : Fin 5 → ℕ) : ℕ := ∑ i, e i * 3 ^ (i : ℕ)

theorem cd_dg {c : ℕ} (h : c < 243) : cd (dg c) = c := by
  simp only [cd, dg, Fin.sum_univ_five]
  norm_num
  omega
theorem cd_add (e f : Fin 5 → ℕ) : cd (e + f) = cd e + cd f := by
  simp [cd, add_mul, Finset.sum_add_distrib]
theorem cd_inj {e f : Fin 5 → ℕ} (he : ∀ i, e i ≤ 2) (hf : ∀ i, f i ≤ 2) (h : cd e = cd f) : e = f := by
  simp only [cd, Fin.sum_univ_five] at h
  norm_num at h
  have h0 := he 0; have h1 := he 1; have h2 := he 2; have h3 := he 3; have h4 := he 4
  have k0 := hf 0; have k1 := hf 1; have k2 := hf 2; have k3 := hf 3; have k4 := hf 4
  funext i
  fin_cases i <;> simp <;> omega

/-- Signed digits smaller than the base are unique. -/
theorem digits_zero {ι : Type*} (s : Finset ι) (n : ι → ℕ) (hn : Set.InjOn n s) (a : ι → ℤ) (B : ℤ)
    (ha : ∀ i ∈ s, |a i| < B) (h : ∑ i ∈ s, a i * B ^ n i = 0) : ∀ i ∈ s, a i = 0 := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    intro i hi
    obtain ⟨j, hj, hmin⟩ := s.exists_min_image n ⟨i, hi⟩
    have hB : 0 < B := lt_of_le_of_lt (abs_nonneg _) (ha i hi)
    have hj0 : a j = 0 := by
      rw [← Finset.add_sum_erase s _ hj] at h
      have hd : B ^ (n j + 1) ∣ ∑ k ∈ s.erase j, a k * B ^ n k := by
        refine Finset.dvd_sum fun k hk => Dvd.dvd.mul_left (pow_dvd_pow _ ?_) _
        have hk' := Finset.mem_erase.mp hk
        have h1 := hmin k hk'.2
        have h2 : n j ≠ n k := fun e => hk'.1 (hn hk'.2 hj e.symm)
        omega
      have hd2 : B ^ (n j + 1) ∣ a j * B ^ n j := by
        have : a j * B ^ n j = -∑ k ∈ s.erase j, a k * B ^ n k := by linarith
        rw [this]; exact (dvd_neg).mpr hd
      rw [pow_succ, mul_comm (a j)] at hd2
      have hd3 : B ∣ a j := (mul_dvd_mul_iff_left (pow_ne_zero _ hB.ne')).mp hd2
      exact Int.eq_zero_of_abs_lt_dvd hd3 (ha j hj)
    by_cases hij : i = j
    · rw [hij]; exact hj0
    · refine ih (s.erase j) (Finset.erase_ssubset hj) (hn.mono (by simp)) (fun k hk => ha k (Finset.mem_of_mem_erase hk)) ?_ i
        (Finset.mem_erase.mpr ⟨hij, hi⟩)
      rw [← Finset.add_sum_erase s _ hj, hj0] at h
      simpa using h

variable {R : Type*} [CommRing R]

/-- Value of a formal sum as a number. -/
noncomputable def NF (bits g : ℕ) : Fo →ₗ[ℤ] ℤ := Finsupp.linearCombination ℤ fun q => 2 ^ (bits * (q.2 + g * cd q.1))
/-- Value of a formal sum in the ring. -/
noncomputable def RF (x : Fin 5 → R) (P : ℕ → R) : Fo →ₗ[ℤ] R := Finsupp.linearCombination ℤ fun q => (∏ i, x i ^ q.1 i) * P q.2

/-- The number `u` and the ring element `r` come from one formal sum with exponents at most `t`, pivots below `g`, coefficients
at most `b`. -/
def Rel (bits g : ℕ) (x : Fin 5 → R) (P : ℕ → R) (t b : ℕ) (u : Num) (r : R) : Prop :=
  ∃ f : Fo, (∀ q ∈ f.support, (∀ i, q.1 i ≤ t) ∧ q.2 < g) ∧ (∀ q, |f q| ≤ b) ∧ NF bits g f = u.v ∧ RF x P f = r

variable {bits g : ℕ} {x : Fin 5 → R} {P : ℕ → R}

theorem Rel.zero (t b : ℕ) : Rel bits g x P t b .z 0 := ⟨0, by simp, by simp, by simp, by simp⟩
theorem Rel.mono {t b t' b' : ℕ} {u : Num} {r : R} (h : Rel bits g x P t b u r) (ht : t ≤ t') (hb : b ≤ b') :
    Rel bits g x P t' b' u r := by
  obtain ⟨f, h1, h2, h3, h4⟩ := h
  exact ⟨f, fun q hq => ⟨fun i => ((h1 q hq).1 i).trans ht, (h1 q hq).2⟩, fun q => (h2 q).trans (by exact_mod_cast hb), h3, h4⟩
theorem Rel.add {t b b' : ℕ} {u u' : Num} {r r' : R} (h : Rel bits g x P t b u r) (h' : Rel bits g x P t b' u' r') :
    Rel bits g x P t (b + b') (ladd u u') (r + r') := by
  classical
  obtain ⟨f, h1, h2, h3, h4⟩ := h
  obtain ⟨f', h1', h2', h3', h4'⟩ := h'
  refine ⟨f + f', fun q hq => ?_, fun q => ?_, by rw [map_add, h3, h3', ladd_v], by rw [map_add, h4, h4']⟩
  · rcases Finset.mem_union.mp (Finsupp.support_add hq) with h | h
    · exact h1 q h
    · exact h1' q h
  · rw [Finsupp.add_apply]; push_cast
    exact (abs_add_le _ _).trans (add_le_add (h2 q) (h2' q))
theorem Rel.smul {t b : ℕ} {u : Num} {r : R} (h : Rel bits g x P t b u r) (c : ℕ) :
    Rel bits g x P t (((c : ℤ) - 512).natAbs * b) (lsm c u) ((((c : ℤ) - 512 : ℤ) : R) * r) := by
  obtain ⟨f, h1, h2, h3, h4⟩ := h
  refine ⟨((c : ℤ) - 512) • f, fun q hq => h1 q (Finsupp.support_smul hq), fun q => ?_, by rw [map_smul, h3, lsm_v, smul_eq_mul],
    by rw [map_smul, h4, zsmul_eq_mul]⟩
  rw [Finsupp.smul_apply, smul_eq_mul, abs_mul]; push_cast
  exact mul_le_mul_of_nonneg_left (h2 q) (abs_nonneg _)

theorem Rel.neg {t b : ℕ} {u u' : Num} {r : R} (h : Rel bits g x P t b u r) (hu : u'.v = -u.v) : Rel bits g x P t b u' (-r) := by
  obtain ⟨f, h1, h2, h3, h4⟩ := h
  exact ⟨-f, fun q hq => h1 q (by simpa using hq), fun q => by simpa using h2 q, by rw [map_neg, h3, hu], by rw [map_neg, h4]⟩

theorem Rel.shift {t b t' : ℕ} {u : Num} {r : R} (h : Rel bits g x P t b u r) {c : ℕ} (hc : c < 243) (hd : ∀ i, dg c i ≤ t') :
    Rel bits g x P (t + t') b (lshl (bits * g * c) u) (mon x c * r) := by
  classical
  obtain ⟨f, h1, h2, h3, h4⟩ := h
  let σ : (Fin 5 → ℕ) × ℕ → (Fin 5 → ℕ) × ℕ := fun q => (q.1 + dg c, q.2)
  have hσ : Function.Injective σ := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [σ, Prod.mk.injEq, add_left_inj] at h
    exact Prod.ext h.1 h.2
  refine ⟨f.mapDomain σ, fun q hq => ?_, fun q => ?_, ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hq)
    exact ⟨fun i => add_le_add ((h1 p hp).1 i) (hd i), (h1 p hp).2⟩
  · by_cases hq : q ∈ Set.range σ
    · obtain ⟨p, rfl⟩ := hq
      rw [Finsupp.mapDomain_apply_of_injective hσ]; exact h2 p
    · rw [Finsupp.mapDomain_notin_range _ _ hq]; simp
  · rw [lshl_v, ← h3, NF, Finsupp.linearCombination_mapDomain, ← smul_eq_mul, ← map_smul]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum]
    rw [Finsupp.support_smul_eq (by positivity)]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Function.comp, σ, cd_add, cd_dg hc, Finsupp.smul_apply, smul_eq_mul]
    rw [show bits * (q.2 + g * (cd q.1 + c)) = bits * g * c + bits * (q.2 + g * cd q.1) by ring, pow_add]; ring
  · rw [← h4, RF, Finsupp.linearCombination_mapDomain]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Function.comp, σ, mon, Pi.add_apply, pow_add, Finset.prod_mul_distrib, zsmul_eq_mul]; ring

/-- An entry of a table. -/
theorem Rel.entry {t b t' : ℕ} {u : Num} {r : R} (h : Rel bits g x P t b u r) (e : En) (hc : e.c < 243) (hd : ∀ i, dg e.c i ≤ t') :
    Rel bits g x P (t + t') b (En.rec (fun c _ => lshl (bits * g * c) u) (fun c _ => lneg (bits * g * c) u) e) (e.val x * r) := by
  cases e with
  | e0 c s => exact h.shift hc hd
  | e1 c s =>
    have := (h.shift (c := c) hc hd).neg (u' := lneg (bits * g * c) u) (by rw [lneg_v, lshl_v])
    simpa [En.val, neg_mul] using this

theorem Rel.eq {b b' : ℕ} {u u' : Num} {r r' : R} (h : Rel bits g x P 2 b u r) (h' : Rel bits g x P 2 b' u' r')
    (he : leq u u' = true) (hb : b + b' < 2 ^ bits) : r = r' := by
  classical
  obtain ⟨f, h1, h2, h3, h4⟩ := h
  obtain ⟨f', h1', h2', h3', h4'⟩ := h'
  have hz : f - f' = 0 := by
    have hs : ∀ q ∈ (f - f').support, (∀ i, q.1 i ≤ 2) ∧ q.2 < g := fun q hq => by
      rcases Finset.mem_union.mp (Finsupp.support_sub hq) with h | h
      · exact h1 q h
      · exact h1' q h
    have h0 : NF bits g (f - f') = 0 := by rw [map_sub, h3, h3', leq_v he, sub_self]
    rw [NF, Finsupp.linearCombination_apply, Finsupp.sum] at h0
    simp only [smul_eq_mul, pow_mul] at h0
    have := digits_zero (f - f').support (fun q => q.2 + g * cd q.1) ?_ (f - f') (2 ^ bits) (fun q _ => ?_) h0
    · ext q
      by_cases hq : q ∈ (f - f').support
      · exact this q hq
      · simpa using hq
    · intro q hq q' hq' e
      have a := hs q hq; have a' := hs q' hq'
      simp only at e
      have hg : 0 < g := by omega
      have e1 : q.2 = q'.2 := by
        have := congrArg (· % g) e
        simpa [Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt a'.2] using this
      have e2 : cd q.1 = cd q'.1 := by
        rw [e1] at e
        exact Nat.eq_of_mul_eq_mul_left hg (by omega)
      exact Prod.ext (cd_inj a.1 a'.1 e2) e1
    · change |f q - f' q| < 2 ^ bits
      calc |f q - f' q| ≤ |f q| + |f' q| := abs_sub _ _
        _ ≤ b + b' := add_le_add (h2 q) (h2' q)
        _ < 2 ^ bits := by exact_mod_cast hb
  rw [← h4, ← h4', sub_eq_zero.mp hz]

end CoverFour.Automaton
