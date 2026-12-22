import ThreeVertices.SmallPieces
import ThreeVertices.CubeStatements

/-! # Theorem 9.1 from the statements of `CubeStatements.lean` (step 18 of `README.md`) -/

open KGW KGW.PS ForestCorrelations Finset
open scoped Classical

namespace Three

set_option maxRecDepth 20000
attribute [local irreducible] ed0 ed1 ed2 ed3 ed4 ed5 edAll Ph PT

theorem perm01 : ∀ a b : Fin 4, a ≠ b → ∃ σ : Equiv.Perm (Fin 4), σ 0 = a ∧ σ 1 = b := by
  decide +kernel
theorem four : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
theorem three : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
theorem ne_succ3 : ∀ k : Fin 3, k ≠ k + 1 := by decide

theorem perm3 : ∀ k l : Fin 3, l ≠ k → ∃ σ : Equiv.Perm (Fin 3), σ 2 = k ∧ σ 0 = l := by decide +kernel
theorem perm4 : ∀ a b c : Fin 4, a ≠ b → c ≠ a → c ≠ b → ∃ σ : Equiv.Perm (Fin 4), σ 0 = a ∧ σ 1 = b ∧ σ 2 = c := by
  decide +kernel

section
variable (hP : PT_perm_st) (hg : perm_st)
include hP hg

theorem strict_perm (σ : Equiv.Perm (Fin 3)) (τ : Equiv.Perm (Fin 4)) (s : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ) :
    Strict (PT (fun i a => s (σ i) (τ a)) (fun k => r (σ k))) ↔ Strict (PT s r) := by
  have h1 := hP.2 τ (fun i => s (σ i)) (fun k => r (σ k))
  have h2 := hP.1 σ s r
  rw [h1, h2, Strict, Strict, (hg τ _).1, (hg τ _).2]

theorem good_perm (σ : Equiv.Perm (Fin 3)) (τ : Equiv.Perm (Fin 4)) (s : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ) :
    Good (PT (fun i a => s (σ i) (τ a)) (fun k => r (σ k))) ↔ Good (PT s r) := by
  have h1 := hP.2 τ (fun i => s (σ i)) (fun k => r (σ k))
  have h2 := hP.1 σ s r
  rw [h1, h2, (hg τ _).2]
end

/-- Pattern `D`/`D'` in any position. -/
theorem Dg (hP : PT_perm_st) (hg : perm_st) (hD : D_st) (k l : Fin 3) (a b c : Fin 4) (hlk : l ≠ k) (hab : a ≠ b)
    (hca : c ≠ a) (hcb : c ≠ b) (s : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ) (hn : NnG s r) (hr : ∀ k, 0 < r k)
    (h1 : s k a = 0) (h2 : s k b = 0)
    (h : ∀ i x, ¬ (i = k ∧ (x = a ∨ x = b)) → ¬ (i = l ∧ x = c) → 0 < s i x) : Strict (PT s r) := by
  obtain ⟨σ, s2, s0⟩ := perm3 k l hlk
  obtain ⟨τ, t0, t1, t2⟩ := perm4 a b c hab hca hcb
  rw [← strict_perm hP hg σ τ]
  refine hD _ _ ⟨fun _ _ => hn.1 _ _, fun _ => hn.2 _⟩ (fun _ => hr _) (by simp only [s2, t0]; exact h1)
    (by simp only [s2, t1]; exact h2) fun i x hi hx => h _ _ ?_ ?_
  · rintro ⟨e1, e2⟩
    exact hi ⟨σ.injective (e1.trans s2.symm), e2.imp (fun e => τ.injective (e.trans t0.symm)) fun e => τ.injective (e.trans t1.symm)⟩
  · rintro ⟨e1, e2⟩
    exact hx ⟨σ.injective (e1.trans s0.symm), τ.injective (e2.trans t2.symm)⟩

theorem adm_ad {T : Tab} (h : Admissible T) {v : Fin 6 → ℝ} (hv : ∀ i, 0 ≤ v i) : Admissible (ad v T) := by
  have hN : Nn T := ⟨h.1, h.2.1⟩
  have hP : Pos T := ⟨Zt_pos hN, h.2.2⟩
  have h1 := Nn_ad hN hv
  exact ⟨h1.1, h1.2, (Pos_edAll hN hP (hv 0) (hv 1) (hv 2) (hv 3) (hv 4) (hv 5)).2⟩

/-- Edge removal in the position used: the inner vertex 2 and the terminal 0 are not joined, terminal 3 is joined to all
inner vertices, the terminals 1 and 2 each to one of the inner vertices of `Γ_i` and `Γ_j`. -/
theorem remove (hrem : removal2_st) (hR : reduction_st) (hA : PT_adm_st) (s : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ)
    (hn : NnG s r) (h20 : s 2 0 = 0) (h00 : 0 < s 0 0) (h10 : 0 < s 1 0) (hr : 0 < r 2) (h3 : ∀ i, 0 < s i 3)
    (hi : ∀ a : Fin 4, a ≠ 0 → 0 < s 1 a ∨ 0 < s 2 a) (hj : ∀ a : Fin 4, a ≠ 0 → 0 < s 0 a ∨ 0 < s 2 a)
    (hp : ∀ a b, 0 < a → 0 < b → Good (Gp s r a b))
    (hs : (∀ e, 0 < e → 0 < Ph (Gi s r e)) ∨ ∀ a b, 0 < a → 0 < b → 0 < Ph (Gp s r a b)) : Strict (PT s r) := by
  have hAs : Admissible (PT s r) := by
    refine hA s r hn ⟨3, fun a => ?_⟩
    by_cases ha : a = 0
    · exact ⟨0, ha ▸ h00, h3 0⟩
    · exact (hi a ha).elim (fun h => ⟨1, h, h3 1⟩) fun h => ⟨2, h, h3 2⟩
  obtain ⟨e, a, b, he, ha, hb, H⟩ := hrem s r hn h20 h00 h10 hr hAs
  have hv : ∀ i : Fin 3, ∀ k, 0 ≤ (![s i 1, s i 2, s i 3, 0, 0, 0] : Fin 6 → ℝ) k := by
    intro i k; fin_cases k <;> simp [hn.1]
  have small : ∀ (p q : Fin 4 → ℝ) (c : ℝ), (∀ x, 0 ≤ p x) → (∀ x, 0 ≤ q x) → 0 ≤ c → 0 < p 3 → 0 < q 3 →
      (∀ x, 0 < p x ∨ 0 < q x) → Admissible (PT ![p, q, 0] ![0, 0, c]) ∧ Good (PT ![p, q, 0] ![0, 0, c]) := by
    intro p q c hp hq hc p3 q3 hpq
    have hn' : NnG ![p, q, 0] ![0, 0, c] := by
      constructor
      · intro i x; fin_cases i <;> simp [hp, hq]
      · intro k; fin_cases k <;> simp [hc]
    refine ⟨hA _ _ hn' ⟨3, fun x => (hpq x).elim (fun h => ⟨0, ?_, ?_⟩) fun h => ⟨1, ?_, ?_⟩⟩, hR _ _ hn' (by simp) (by simp)⟩ <;>
      simpa
  have hGi : Admissible (Gi s r e) ∧ Good (Gi s r e) := by
    obtain ⟨A, G⟩ := small ![e, s 1 1, s 1 2, s 1 3] ![r 1, s 2 1, s 2 2, s 2 3] (r 0)
      (by intro x; fin_cases x <;> simp [hn.1, he.le]) (by intro x; fin_cases x <;> simp [hn.1, hn.2]) (hn.2 0)
      (by simpa using h3 1) (by simpa using h3 2)
      (by intro x; fin_cases x
          · exact Or.inl (by simpa using he)
          · simpa using hi 1 (by decide)
          · simpa using hi 2 (by decide)
          · exact Or.inl (by simpa using h3 1))
    exact ⟨adm_ad A (hv 0), G.add_edges (hv 0)⟩
  have hGj : Admissible (Gj s r e) ∧ Good (Gj s r e) := by
    obtain ⟨A, G⟩ := small ![e, s 0 1, s 0 2, s 0 3] ![r 0, s 2 1, s 2 2, s 2 3] (r 1)
      (by intro x; fin_cases x <;> simp [hn.1, he.le]) (by intro x; fin_cases x <;> simp [hn.1, hn.2]) (hn.2 1)
      (by simpa using h3 0) (by simpa using h3 2)
      (by intro x; fin_cases x
          · exact Or.inl (by simpa using he)
          · simpa using hj 1 (by decide)
          · simpa using hj 2 (by decide)
          · exact Or.inl (by simpa using h3 0))
    exact ⟨adm_ad A (hv 1), G.add_edges (hv 1)⟩
  have hGp : Admissible (Gp s r a b) := by
    refine hA _ _ ⟨?_, ?_⟩ ⟨3, fun x => ?_⟩
    · intro i x; fin_cases i <;> fin_cases x <;> simp [hn.1, ha.le, hb.le]
    · intro k; fin_cases k <;> simp [hn.2]
    · fin_cases x
      · exact ⟨0, by simpa using ha, by simpa using h3 0⟩
      · exact (hi 1 (by decide)).elim (fun h => ⟨1, by simpa using h, by simpa using h3 1⟩) fun h => ⟨2, by simpa using h, by simpa using h3 2⟩
      · exact (hi 2 (by decide)).elim (fun h => ⟨1, by simpa using h, by simpa using h3 1⟩) fun h => ⟨2, by simpa using h, by simpa using h3 2⟩
      · exact ⟨1, by simpa using h3 1, by simpa using h3 1⟩
  exact H hGi.1 hGi.2 hGj.1 hGj.2 hGp (hp a b ha hb) (hs.imp (fun h => h e he) fun h => h a b ha hb)

/-- The cube theorem for the terminals 0 and 1 of `PT`. -/
theorem cube_PT (hc : cube2_st) (s : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ) (hn : NnG s r)
    (h0 : ∀ i, 0 < s i 0) (h1 : ∀ i, 0 < s i 1)
    (hf : ∀ s' : Fin 3 → Fin 4 → ℝ, NnG s' r → (∀ i, s' i 2 = s i 2 ∧ s' i 3 = s i 3) →
      (∃ i₀, ∃ a₀ : Fin 4, (a₀ = 0 ∨ a₀ = 1) ∧ s' i₀ a₀ = 0 ∧
        ∀ i a, (a = 0 ∨ a = 1) → ¬ (i = i₀ ∧ a = a₀) → 0 < s' i a) → Strict (PT s' r)) : Good (PT s r) := by
  let U : Fin 3 → ℝ := fun i => s i 0 + s i 1
  have hU : ∀ i, 0 < U i := fun i => add_pos (h0 i) (h1 i)
  have key := hc U (fun i => s i 2) (fun i => s i 3) r hU (fun i => hn.1 i 2) (fun i => hn.1 i 3) hn.2 ?_
    (fun i => s i 0 / U i) fun i => ⟨div_pos (h0 i) (hU i), (div_lt_one (hU i)).2 (lt_add_of_pos_right _ (h1 i))⟩
  · have e : CT U (fun i => s i 2) (fun i => s i 3) r (fun i => s i 0 / U i) = PT s r := by
      unfold CT; congr 1; funext i a
      have := (hU i).ne'
      fin_cases a
      · show U i * (s i 0 / U i) = s i 0
        field_simp
      · show U i * (1 - s i 0 / U i) = s i 1
        field_simp; simp [U]
      · rfl
      · rfl
    rwa [e] at key
  · rintro x ⟨i₀, hi₀, hx⟩
    have nn : ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by
      intro i
      by_cases h : i = i₀
      · subst h; rcases hi₀ with h | h <;> rw [h] <;> norm_num
      · exact ⟨(hx i h).1.le, (hx i h).2.le⟩
    refine hf _ ⟨?_, hn.2⟩ (fun i => ⟨rfl, rfl⟩) ?_
    · intro i a
      fin_cases a
      · exact mul_nonneg (hU i).le (nn i).1
      · exact mul_nonneg (hU i).le (sub_nonneg.2 (nn i).2)
      · exact hn.1 i 2
      · exact hn.1 i 3
    · rcases hi₀ with h | h
      · refine ⟨i₀, 0, Or.inl rfl, by show U i₀ * x i₀ = 0; rw [h, mul_zero], ?_⟩
        rintro i a (rfl | rfl) hne
        · exact mul_pos (hU i) (hx i fun e => hne ⟨e, rfl⟩).1
        · show 0 < U i * (1 - x i)
          by_cases e : i = i₀
          · rw [e, h, sub_zero, mul_one]; exact hU _
          · exact mul_pos (hU i) (sub_pos.2 (hx i e).2)
      · refine ⟨i₀, 1, Or.inr rfl, by show U i₀ * (1 - x i₀) = 0; rw [h, sub_self, mul_zero], ?_⟩
        rintro i a (rfl | rfl) hne
        · show 0 < U i * x i
          by_cases e : i = i₀
          · rw [e, h, mul_one]; exact hU _
          · exact mul_pos (hU i) (hx i e).1
        · exact mul_pos (hU i) (sub_pos.2 (hx i fun e => hne ⟨e, rfl⟩).2)

/-! ## The patterns of step 18 -/

theorem ex_tau : ∀ f : Fin 3 → Fin 4, Function.Injective f →
    ∃ τ : Equiv.Perm (Fin 4), τ 0 = f 2 ∧ ∀ i, τ 3 ≠ f i := by decide +kernel
theorem ex_tau' : ∀ f : Fin 3 → Fin 4, Function.Injective f →
    ∃ τ : Equiv.Perm (Fin 4), τ 0 = f 0 ∧ τ 1 = f 1 ∧ τ 2 = f 2 := by decide +kernel

/-- Every inner vertex misses exactly one terminal, and these are different. -/
def PatB (s : Fin 3 → Fin 4 → ℝ) : Prop :=
  ∃ f : Fin 3 → Fin 4, Function.Injective f ∧ ∀ i a, (a = f i → s i a = 0) ∧ (a ≠ f i → 0 < s i a)

theorem PatB.nn {s : Fin 3 → Fin 4 → ℝ} (h : PatB s) (i a) : 0 ≤ s i a := by
  obtain ⟨f, _, h⟩ := h
  by_cases e : a = f i
  · exact ((h i a).1 e).ge
  · exact ((h i a).2 e).le

theorem PatB.perm {s : Fin 3 → Fin 4 → ℝ} (h : PatB s) (σ : Equiv.Perm (Fin 3)) (τ : Equiv.Perm (Fin 4)) :
    PatB (fun i a => s (σ i) (τ a)) := by
  obtain ⟨f, hf, h⟩ := h
  refine ⟨fun i => τ.symm (f (σ i)), fun i j e => σ.injective (hf (τ.symm.injective e)), fun i a => ⟨fun e => ?_, fun e => ?_⟩⟩
  · exact (h _ _).1 (by rw [e]; simp)
  · exact (h _ _).2 fun e' => e (by show a = τ.symm (f (σ i)); rw [← e']; simp)

section Patterns
variable (hP : PT_perm_st) (hg : perm_st) (hR : reduction_st) (hA : PT_adm_st) (hrem : removal2_st)
include hP hg

theorem B0 (hb : base_st) (s : Fin 3 → Fin 4 → ℝ) (h : PatB s) : Strict (PT s 0) := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨τ, t0, t1, t2⟩ := ex_tau' f hf
  have key : ∀ i : Fin 3, ∀ a : Fin 4, a.val = i.val ↔ τ a = f i := by
    intro i a
    have hx : τ (i.castSucc) = f i := by fin_cases i <;> [exact t0; exact t1; exact t2]
    rw [← hx, τ.injective.eq_iff, Fin.ext_iff]; rfl
  have H := fun v hv => hb (fun i a => s i (τ a)) v (fun i a e => (h i _).1 ((key i a).1 e))
    (fun i a e => (h i _).2 fun e' => e ((key i a).2 e')) hv
  have : Strict (PT (fun i a => s i (τ a)) 0) := by
    refine ⟨(good_iff _).2 ⟨(H 0 fun _ => le_refl _).1, fun v hv => (H v hv).2.le⟩, ?_⟩
    have := (H 0 fun _ => le_refl _).2
    rwa [ad_zero] at this
  exact (strict_perm hP hg 1 τ s 0).1 this

include hR hA hrem

theorem Bstep (r : Fin 3 → ℝ) (hr : ∀ k, 0 ≤ r k) (h2 : 0 < r 2)
    (H : ∀ s, PatB s → Strict (PT s ![r 0, r 1, 0])) (s : Fin 3 → Fin 4 → ℝ) (h : PatB s) : Strict (PT s r) := by
  obtain ⟨f, hf, hs⟩ := h
  obtain ⟨τ, t0, t3⟩ := ex_tau f hf
  have hB : PatB (fun i a => s i (τ a)) := PatB.perm ⟨f, hf, hs⟩ 1 τ
  have p2 : ∀ a : Fin 4, a ≠ 0 → 0 < s 2 (τ a) := fun a ha => (hs 2 _).2 fun e => ha (τ.injective (e.trans t0.symm))
  have p0 : ∀ i : Fin 3, i ≠ 2 → 0 < s i (τ 0) := fun i hi => (hs i _).2 fun e => hi (hf (e.symm.trans t0))
  have hG : ∀ a b, 0 < a → 0 < b → Strict (Gp (fun i a => s i (τ a)) r a b) := by
    intro a b ha hb
    refine H _ ⟨fun i => τ.symm (f i), fun i j e => hf (τ.symm.injective e), fun i x => ?_⟩
    have e0 : ∀ i : Fin 3, i ≠ 2 → (0 : Fin 4) ≠ τ.symm (f i) := fun i hi e =>
      hi (hf (by rw [← t0, e]; simp))
    have g : ∀ i x, (x = τ.symm (f i) → s i (τ x) = 0) ∧ (x ≠ τ.symm (f i) → 0 < s i (τ x)) := fun i x =>
      ⟨fun e => (hs i _).1 (by rw [e]; simp), fun e => (hs i _).2 fun e' => e (by rw [← e']; simp)⟩
    by_cases hx : x = 0 ∧ i ≠ 2
    · obtain ⟨rfl, hi⟩ := hx
      refine ⟨fun e => (e0 i hi e).elim, fun _ => ?_⟩
      fin_cases i
      · exact ha
      · exact hb
      · exact (hi rfl).elim
    · have : (![![a, s 0 (τ 1), s 0 (τ 2), s 0 (τ 3)], ![b, s 1 (τ 1), s 1 (τ 2), s 1 (τ 3)], fun a => s 2 (τ a)]
          : Fin 3 → Fin 4 → ℝ) i x = s i (τ x) := by
        fin_cases i
        · fin_cases x
          · exact (hx ⟨rfl, by decide⟩).elim
          · rfl
          · rfl
          · rfl
        · fin_cases x
          · exact (hx ⟨rfl, by decide⟩).elim
          · rfl
          · rfl
          · rfl
        · rfl
      rw [this]; exact g i x
  refine (strict_perm hP hg 1 τ s r).1 (remove hrem hR hA (fun i a => s i (τ a)) r ⟨fun i a => hB.nn i a, hr⟩
    ((hs 2 _).1 t0) (p0 0 (by decide)) (p0 1 (by decide)) h2 (fun i => (hs i _).2 (t3 i)) (fun a ha => Or.inr (p2 a ha))
    (fun a ha => Or.inr (p2 a ha)) (fun a b ha hb => (hG a b ha hb).1) (Or.inr fun a b ha hb => (hG a b ha hb).2))

theorem Ball (hb : base_st) (s : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ) (hr : ∀ k, 0 ≤ r k) (h : PatB s) :
    Strict (PT s r) := by
  have A1 : ∀ c : ℝ, 0 ≤ c → ∀ s, PatB s → Strict (PT s ![0, 0, c]) := by
    intro c hc s h
    rcases hc.lt_or_eq with h0 | h0
    · refine Bstep hP hg hR hA hrem _ (by intro k; fin_cases k <;> simp [hc]) h0 (fun s h => ?_) s h
      have e : (![(![0, 0, c] : Fin 3 → ℝ) 0, (![0, 0, c] : Fin 3 → ℝ) 1, 0] : Fin 3 → ℝ) = 0 := by
        funext k; fin_cases k <;> rfl
      rw [e]; exact B0 hP hg hb s h
    · have e : (![0, 0, c] : Fin 3 → ℝ) = 0 := by rw [← h0]; funext k; fin_cases k <;> rfl
      rw [e]; exact B0 hP hg hb s h
  have A1' : ∀ c : ℝ, 0 ≤ c → ∀ s, PatB s → Strict (PT s ![c, 0, 0]) := by
    intro c hc s h
    rw [← strict_perm hP hg (Equiv.swap 0 2) 1]
    have e : (fun k => (![c, 0, 0] : Fin 3 → ℝ) (Equiv.swap 0 2 k)) = ![0, 0, c] := by
      funext k; fin_cases k <;> rfl
    rw [e]; exact A1 c hc _ (h.perm _ _)
  have A2 : ∀ c d : ℝ, 0 ≤ c → 0 ≤ d → ∀ s, PatB s → Strict (PT s ![c, 0, d]) := by
    intro c d hc hd s h
    rcases hd.lt_or_eq with h0 | h0
    · exact Bstep hP hg hR hA hrem _ (by intro k; fin_cases k <;> simp [hc, hd]) h0 (fun s h => A1' c hc s h) s h
    · rw [← h0]; exact A1' c hc s h
  have A2' : ∀ c d : ℝ, 0 ≤ c → 0 ≤ d → ∀ s, PatB s → Strict (PT s ![c, d, 0]) := by
    intro c d hc hd s h
    rw [← strict_perm hP hg (Equiv.swap 1 2) 1]
    have e : (fun k => (![c, d, 0] : Fin 3 → ℝ) (Equiv.swap 1 2 k)) = ![c, 0, d] := by
      funext k; fin_cases k <;> rfl
    rw [e]; exact A2 c d hc hd _ (h.perm _ _)
  rcases (hr 2).lt_or_eq with h0 | h0
  · exact Bstep hP hg hR hA hrem r hr h0 (fun s h => A2' _ _ (hr 0) (hr 1) s h) s h
  · have e : r = ![r 0, r 1, 0] := by funext k; fin_cases k <;> [rfl; rfl; exact h0.symm]
    rw [e]; exact A2' _ _ (hr 0) (hr 1) s h

omit hP hg hR hA hrem in
/-- A limit in the inner edge 2. -/
theorem limit_r2 (hcont : PT_cont_st) (s : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ) (h14 : 0 < PT s ![r 0, r 1, 0] 14)
    (h : ∀ ε : ℝ, 0 < ε → Good (PT s ![r 0, r 1, ε])) : Good (PT s ![r 0, r 1, 0]) := by
  have hc : Continuous fun ε : ℝ => PT s ![r 0, r 1, ε] := by
    have : Continuous fun ε : ℝ => ((s, ![r 0, r 1, ε]) : (Fin 3 → Fin 4 → ℝ) × (Fin 3 → ℝ)) := by
      refine continuous_const.prodMk (continuous_pi fun k => ?_)
      fin_cases k
      · exact continuous_const
      · exact continuous_const
      · exact continuous_id
    exact hcont.comp this
  exact good_of_small (f := fun ε : ℝ => PT s ![r 0, r 1, ε]) hc.continuousAt h h14

/-- One removal for the patterns `Q` and `O1`. -/
theorem Rstep (hS : S2_st) (hcont : PT_cont_st) (hnn : PT_nn_st) (s : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ)
    (hn : NnG s r) (hr : ∀ k, 0 < r k) (h20 : s 2 0 = 0) (h2 : ∀ a, a ≠ 0 → 0 < s 2 a) (h1 : ∀ a, 0 < s 1 a)
    (h0 : 0 < s 0 0) (h3 : 0 < s 0 3)
    (hG : ∀ s' r', NnG s' r' → (∀ k, 0 < r' k) → s' 2 = s 2 → (∀ a, a ≠ 0 → s' 0 a = s 0 a ∧ s' 1 a = s 1 a) →
      0 < s' 0 0 → 0 < s' 1 0 → Good (PT s' r')) : Strict (PT s r) := by
  refine remove hrem hR hA s r hn h20 h0 (h1 0) (hr 2) (by intro i; fin_cases i <;> [exact h3; exact h1 3; exact h2 3 (by decide)])
    (fun a _ => Or.inl (h1 a)) (fun a ha => Or.inr (h2 a ha)) (fun a b ha hb => ?_) (Or.inl fun e he => ?_)
  · have hn' : ∀ c : ℝ, 0 ≤ c → NnG ![![a, s 0 1, s 0 2, s 0 3], ![b, s 1 1, s 1 2, s 1 3], s 2] ![r 0, r 1, c] := by
      intro c hc
      constructor
      · intro i x; fin_cases i <;> fin_cases x <;> simp [hn.1, ha.le, hb.le]
      · intro k; fin_cases k <;> simp [hn.2, hc]
    refine limit_r2 hcont _ r (hnn _ _ (hn' 0 le_rfl)).2 fun ε hε => hG _ _ (hn' ε hε.le) ?_ rfl ?_ ha hb
    · intro k; fin_cases k <;> [exact hr 0; exact hr 1; exact hε]
    · intro x hx; fin_cases x
      · exact (hx rfl).elim
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
  · refine (hS _ _ (r 0) _ ?_ ?_ (hr 0) ?_ ?_).2
    · intro i; fin_cases i <;> [exact he; exact h1 1; exact h1 2; exact h1 3]
    · intro i; fin_cases i <;> [exact hr 1; exact h2 1 (by decide); exact h2 2 (by decide); exact h2 3 (by decide)]
    · intro k; fin_cases k <;> simp [hn.1]
    · exact h3

omit hP hg hR hA hrem in
theorem ex_Q : ∀ (k l : Fin 3) (a b : Fin 4), l ≠ k → a ≠ b →
    ∃ (σ : Equiv.Perm (Fin 3)) (τ : Equiv.Perm (Fin 4)), σ 2 = k ∧ σ 0 = l ∧ τ 0 = a ∧ τ 1 = b := by
  intro k l a b h1 h2
  obtain ⟨σ, s2, s0⟩ := perm3 k l h1
  obtain ⟨τ, t0, t1⟩ := perm01 a b h2
  exact ⟨σ, τ, s2, s0, t0, t1⟩

/-- Pattern `Q`: two inner vertices miss one terminal each, different ones. -/
theorem Qg (hb : base_st) (hD : D_st) (hS : S2_st) (hcont : PT_cont_st) (hnn : PT_nn_st) (hc : cube2_st)
    (k l : Fin 3) (a b : Fin 4) (hlk : l ≠ k) (hab : a ≠ b)
    (s : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ) (hn : NnG s r) (hr : ∀ k, 0 < r k) (h1 : s k a = 0) (h2 : s l b = 0)
    (h : ∀ i x, ¬ (i = k ∧ x = a) → ¬ (i = l ∧ x = b) → 0 < s i x) : Strict (PT s r) := by
  have G : ∀ s r, NnG s r → (∀ k, 0 < r k) → s 2 0 = 0 → s 0 1 = 0 →
      (∀ i x, ¬ (i = 2 ∧ x = 0) → ¬ (i = 0 ∧ x = 1) → 0 < s i x) → Good (PT s r) := by
    intro s r hn hr h1 h2 h
    obtain ⟨τ, t0, t1, t2, t3⟩ : ∃ τ : Equiv.Perm (Fin 4), τ 0 = 2 ∧ τ 1 = 3 ∧ τ 2 = 0 ∧ τ 3 = 1 := by decide +kernel
    refine (good_perm hP hg 1 τ s r).1 (cube_PT hc _ _ ⟨fun _ _ => hn.1 _ _, hn.2⟩ (fun i => ?_) (fun i => ?_) ?_)
    · show 0 < s i (τ 0)
      rw [t0]; exact h _ _ (by simp) (by simp)
    · show 0 < s i (τ 1)
      rw [t1]; exact h _ _ (by simp) (by simp)
    · rintro s' hn' hs ⟨i₀, a₀, ha₀, hz, hpos⟩
      have c2 : ∀ i, s' i 2 = s i 0 := fun i => by have := (hs i).1; simpa [t2] using this
      have c3 : ∀ i, s' i 3 = s i 1 := fun i => by have := (hs i).2; simpa [t3] using this
      have a2 : (2 : Fin 4) ≠ a₀ := by rcases ha₀ with e | e <;> rw [e] <;> decide
      have a3 : (3 : Fin 4) ≠ a₀ := by rcases ha₀ with e | e <;> rw [e] <;> decide
      have all : ∀ i x, ¬ (i = i₀ ∧ x = a₀) → ¬ (i = 2 ∧ x = 2) → ¬ (i = 0 ∧ x = 3) → 0 < s' i x := by
        intro i x e1 e2 e3
        have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := four x
        rcases hx with e | e | e | e
        · exact hpos i x (Or.inl e) e1
        · exact hpos i x (Or.inr e) e1
        · subst e; rw [c2]; exact h _ _ (fun e => e2 ⟨e.1, rfl⟩) (by simp)
        · subst e; rw [c3]; exact h _ _ (by simp) (fun e => e3 ⟨e.1, rfl⟩)
      have hi : i₀ = 0 ∨ i₀ = 1 ∨ i₀ = 2 := three i₀
      rcases hi with e | e | e
      · subst e
        exact Dg hP hg hD 0 2 3 a₀ 2 (by decide) a3 (by decide) a2 s' r hn' hr (by rw [c3]; exact h2) hz
          fun i x e1 e2 => all i x (fun e => e1 ⟨e.1, Or.inr e.2⟩) e2 fun e => e1 ⟨e.1, Or.inl e.2⟩
      · subst e
        refine Ball hP hg hR hA hrem hb s' r hn'.2 ⟨![3, a₀, 2], ?_, fun i x => ⟨fun e => ?_, fun e => ?_⟩⟩
        · rcases ha₀ with e | e <;> subst e <;> decide
        · fin_cases i
          · exact e ▸ (c3 0).trans h2
          · exact e ▸ hz
          · exact e ▸ (c2 2).trans h1
        · refine all i x ?_ ?_ ?_ <;> rintro ⟨rfl, rfl⟩ <;> exact e rfl
      · subst e
        exact Dg hP hg hD 2 0 2 a₀ 3 (by decide) a2 (by decide) a3 s' r hn' hr (by rw [c2]; exact h1) hz
          fun i x e1 e2 => all i x (fun e => e1 ⟨e.1, Or.inr e.2⟩) (fun e => e1 ⟨e.1, Or.inl e.2⟩) e2
  have St : ∀ s r, NnG s r → (∀ k, 0 < r k) → s 2 0 = 0 → s 0 1 = 0 →
      (∀ i x, ¬ (i = 2 ∧ x = 0) → ¬ (i = 0 ∧ x = 1) → 0 < s i x) → Strict (PT s r) := by
    intro s r hn hr h1 h2 h
    refine Rstep hP hg hR hA hrem hS hcont hnn s r hn hr h1 (fun a ha => h _ _ (by simp [ha]) (by simp))
      (fun a => h _ _ (by simp) (by simp)) (h _ _ (by simp) (by simp)) (h _ _ (by simp) (by simp)) ?_
    intro s' r' hn' hr' e2 e01 p0 p1
    refine G s' r' hn' hr' (by rw [e2]; exact h1) (by rw [(e01 1 (by decide)).1]; exact h2) fun i x n1 n2 => ?_
    by_cases hx : x = 0
    · subst hx
      fin_cases i
      · exact p0
      · exact p1
      · exact (n1 ⟨rfl, rfl⟩).elim
    · have := h i x n1 n2
      fin_cases i
      · exact (e01 x hx).1 ▸ this
      · exact (e01 x hx).2 ▸ this
      · exact (congrFun e2 x) ▸ this
  obtain ⟨σ, τ, s2, s0, t0, t1⟩ := ex_Q k l a b hlk hab
  rw [← strict_perm hP hg σ τ]
  refine St _ _ ⟨fun _ _ => hn.1 _ _, fun _ => hn.2 _⟩ (fun _ => hr _) (by simp only [s2, t0]; exact h1)
    (by simp only [s0, t1]; exact h2) fun i x e1 e2 => h _ _ ?_ ?_
  · rintro ⟨u, v⟩; exact e1 ⟨σ.injective (u.trans s2.symm), τ.injective (v.trans t0.symm)⟩
  · rintro ⟨u, v⟩; exact e2 ⟨σ.injective (u.trans s0.symm), τ.injective (v.trans t1.symm)⟩

/-- Pattern `O1`: one spoke is missing. -/
theorem O1g (hb : base_st) (hD : D_st) (hS : S2_st) (hcont : PT_cont_st) (hnn : PT_nn_st) (hc : cube2_st)
    (k : Fin 3) (a : Fin 4) (s : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ) (hn : NnG s r) (hr : ∀ k, 0 < r k) (h1 : s k a = 0)
    (h : ∀ i x, ¬ (i = k ∧ x = a) → 0 < s i x) : Strict (PT s r) := by
  have G : ∀ s r, NnG s r → (∀ k, 0 < r k) → s 2 0 = 0 → (∀ i x, ¬ (i = 2 ∧ x = 0) → 0 < s i x) → Good (PT s r) := by
    intro s r hn hr h1 h
    obtain ⟨τ, t0, t1, t2, t3⟩ : ∃ τ : Equiv.Perm (Fin 4), τ 0 = 1 ∧ τ 1 = 2 ∧ τ 2 = 0 ∧ τ 3 = 3 := by decide +kernel
    refine (good_perm hP hg 1 τ s r).1 (cube_PT hc _ _ ⟨fun _ _ => hn.1 _ _, hn.2⟩ (fun i => ?_) (fun i => ?_) ?_)
    · show 0 < s i (τ 0)
      rw [t0]; exact h _ _ (by simp)
    · show 0 < s i (τ 1)
      rw [t1]; exact h _ _ (by simp)
    · rintro s' hn' hs ⟨i₀, a₀, ha₀, hz, hpos⟩
      have c2 : ∀ i, s' i 2 = s i 0 := fun i => by have := (hs i).1; simpa [t2] using this
      have c3 : ∀ i, s' i 3 = s i 3 := fun i => by have := (hs i).2; simpa [t3] using this
      have a2 : (2 : Fin 4) ≠ a₀ := by rcases ha₀ with e | e <;> rw [e] <;> decide
      have a3 : (3 : Fin 4) ≠ a₀ := by rcases ha₀ with e | e <;> rw [e] <;> decide
      have all : ∀ i x, ¬ (i = i₀ ∧ x = a₀) → ¬ (i = 2 ∧ x = 2) → 0 < s' i x := by
        intro i x e1 e2
        have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := four x
        rcases hx with e | e | e | e
        · exact hpos i x (Or.inl e) e1
        · exact hpos i x (Or.inr e) e1
        · subst e; rw [c2]; exact h _ _ fun e => e2 ⟨e.1, rfl⟩
        · subst e; rw [c3]; exact h _ _ (by simp)
      by_cases e : i₀ = 2
      · subst e
        exact Dg hP hg hD 2 0 2 a₀ 3 (by decide) a2 (by decide) a3 s' r hn' hr (by rw [c2]; exact h1) hz
          fun i x e1 _ => all i x (fun e => e1 ⟨e.1, Or.inr e.2⟩) fun e => e1 ⟨e.1, Or.inl e.2⟩
      · exact Qg hP hg hR hA hrem hb hD hS hcont hnn hc 2 i₀ 2 a₀ e a2 s' r hn' hr (by rw [c2]; exact h1) hz
          fun i x e1 e2 => all i x e2 e1
  have St : ∀ s r, NnG s r → (∀ k, 0 < r k) → s 2 0 = 0 → (∀ i x, ¬ (i = 2 ∧ x = 0) → 0 < s i x) → Strict (PT s r) := by
    intro s r hn hr h1 h
    refine Rstep hP hg hR hA hrem hS hcont hnn s r hn hr h1 (fun a ha => h _ _ (by simp [ha]))
      (fun a => h _ _ (by simp)) (h _ _ (by simp)) (h _ _ (by simp)) ?_
    intro s' r' hn' hr' e2 e01 p0 p1
    refine G s' r' hn' hr' (by rw [e2]; exact h1) fun i x n1 => ?_
    by_cases hx : x = 0
    · subst hx
      fin_cases i
      · exact p0
      · exact p1
      · exact (n1 ⟨rfl, rfl⟩).elim
    · have := h i x n1
      fin_cases i
      · exact (e01 x hx).1 ▸ this
      · exact (e01 x hx).2 ▸ this
      · exact (congrFun e2 x) ▸ this
  have h21 : k ≠ k + 1 := ne_succ3 k
  obtain ⟨σ, s2, _⟩ := perm3 k (k + 1) h21.symm
  rw [← strict_perm hP hg σ (Equiv.swap 0 a)]
  refine St _ _ ⟨fun _ _ => hn.1 _ _, fun _ => hn.2 _⟩ (fun _ => hr _) (by simp only [s2, Equiv.swap_apply_left]; exact h1)
    fun i x e1 => h _ _ ?_
  rintro ⟨u, v⟩
  refine e1 ⟨σ.injective (u.trans s2.symm), (Equiv.swap 0 a).injective (v.trans (Equiv.swap_apply_left 0 a).symm)⟩

/-- Theorem 9.1. -/
theorem pieces_of_cube (hb : base_st) (hD : D_st) (hS : S2_st) (hcont : PT_cont_st) (hnn : PT_nn_st) (hc : cube2_st) :
    pieces_st := by
  have O : ∀ s r, (∀ i a, 0 < s i a) → (∀ k, 0 < r k) → Good (PT s r) := by
    intro s r h hr
    refine cube_PT hc s r ⟨fun i a => (h i a).le, fun k => (hr k).le⟩ (fun i => h i 0) (fun i => h i 1) ?_
    rintro s' hn' hs ⟨i₀, a₀, _, hz, hpos⟩
    refine O1g hP hg hR hA hrem hb hD hS hcont hnn hc i₀ a₀ s' r hn' hr hz fun i x e => ?_
    have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := four x
    rcases hx with u | u | u | u
    · exact hpos i x (Or.inl u) e
    · exact hpos i x (Or.inr u) e
    · subst u; rw [(hs i).1]; exact h _ _
    · subst u; rw [(hs i).2]; exact h _ _
  intro s r hn
  have hcf : Continuous fun ε : ℝ => PT (fun i a => s i a + ε) (fun k => r k + ε) := by
    have : Continuous fun ε : ℝ => (((fun i a => s i a + ε), (fun k => r k + ε)) : (Fin 3 → Fin 4 → ℝ) × (Fin 3 → ℝ)) :=
      (continuous_pi fun i => continuous_pi fun a => continuous_const.add continuous_id).prodMk
        (continuous_pi fun k => continuous_const.add continuous_id)
    exact hcont.comp this
  have := good_of_small (f := fun ε : ℝ => PT (fun i a => s i a + ε) (fun k => r k + ε)) hcf.continuousAt
    (fun ε h => O _ _ (fun i a => add_pos_of_nonneg_of_pos (hn.1 i a) h) fun k => add_pos_of_nonneg_of_pos (hn.2 k) h)
    (by simp only [add_zero]; exact (hnn s r hn).2)
  simpa only [add_zero] using this

end Patterns

end Three
