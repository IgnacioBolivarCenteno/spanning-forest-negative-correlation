import CoverFour.Statements
import ForestCorrelations.Edge.Incident
import ForestCorrelations.Edge.Degenerate

/-!
# The theorems from the statements of the steps

`theorem2_of` is the only place where the steps are used: it derives Theorem 1.2. Theorem 1.1 and both parts of Corollary 1.3 are
derived from Theorem 1.2 alone.
-/

open ForestCorrelations Finset
open scoped Classical

namespace CoverFour
universe u v

/-- The Cauchy-Schwarz inequality for the kernel (Proposition 6.1). -/
theorem star_of (h1 : ident1_st) (h2 : ident2_st) (hE : E3_nonneg_st) (hK : psd_st) : StarMassIneq := by
  intro N x y m hx hy
  obtain ⟨hZ, hq⟩ := hK hE N x y hx hy
  have a0 : PS x y 0 1 * Zf (PS x y 0) = Ker x y 0 0 := by rw [← h2 N x y 0]; ring
  have a1 := h2 N x y m
  have a2 := h1 N x y m
  have q := hq 0 m
  rw [← a0, ← a1, ← a2] at q
  set Z := Zf (PS x y 0)
  set A := PS x y 0 1
  set B := PS x y m 1
  set R := Rf (PS x y m)
  -- the form `A Z s² + 2 Z B s t + R t²` is nonnegative
  have key : (Z * B) ^ 2 ≤ (A * Z) * R := by
    have hA : 0 ≤ A * Z := by have := q 1 0; nlinarith
    rcases hA.eq_or_lt with h | h
    · have hR : 0 ≤ R := by have := q 0 1; nlinarith
      have hzb : Z * B = 0 := by
        by_contra hne
        have := q (-(R + 1) / (2 * (Z * B))) 1
        have e : 2 * (-(R + 1) / (2 * (Z * B))) * 1 * (Z * B) = -(R + 1) := by
          generalize Z * B = z at hne ⊢
          field_simp
        rw [← h] at this
        linarith
      rw [hzb, ← h]; simp
    · have := q (-(Z * B)) (A * Z)
      have e : (-(Z * B)) ^ 2 * (A * Z) + 2 * (-(Z * B)) * (A * Z) * (Z * B) + (A * Z) ^ 2 * R
          = (A * Z) * ((A * Z) * R - (Z * B) ^ 2) := by ring
      rw [e] at this
      linarith [nonneg_of_mul_nonneg_right this h]
  have k1 : (Z * B) ^ 2 = Z * (Z * B ^ 2) := by ring
  have k2 : A * Z * R = Z * (A * R) := by ring
  have : Z * (Z * B ^ 2) ≤ Z * (A * R) := by rw [← k1, ← k2]; exact key
  exact le_of_mul_le_mul_left this hZ

section
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E]

/-- Theorem 8.1: `d` outside the cover, or in the cover. -/
theorem mass_ineq_of_cover (hI : InnerMassIneq) (hm : model_st.{u, v}) (hp : pendant_st.{u, v}) (G : Network V E) (w : E → ℝ)
    (hw : ∀ g, 0 ≤ w g) (t : Fin 4 → V) (ht : Function.Injective t) (hc : ∀ g, 0 < w g → (∃ i, t i = G.src g) ∨ ∃ i, t i = G.dst g) (d : V)
    (hd : t 0 ≠ d) (h0 : ∀ g, Link G g (t 0) d → w g = 0) : MassIneq G w (t 0) d := by
  by_cases hdt : ∃ i, t i = d
  · refine hp G w hw _ _ hd ?_
    obtain ⟨es, N, x, y, he, hx, hy, e0, em⟩ := hm (pend G d) (fun e => e.elim 1 w)
      (by rintro (_ | g) <;> simp [hw]) (fun i => some (t i)) (fun i j h => ht (Option.some.inj h)) none (by simp)
      (by
        rintro (_ | g) hg
        · left; obtain ⟨i, hi⟩ := hdt; exact ⟨i, by simp [pend, hi]⟩
        · rcases hc g hg with ⟨i, hi⟩ | ⟨i, hi⟩
          · left; exact ⟨i, by simp [pend, hi]⟩
          · right; exact ⟨i, by simp [pend, hi]⟩)
      (by
        rintro (_ | g) hg
        · exfalso; simp [Link, pend] at hg; exact hd hg.symm
        · exfalso; simp [Link, pend] at hg)
    intro m m0 m1
    obtain ⟨ν, μ, h⟩ := em m m0 m1
    rw [e0, h]; exact hI es N x y ν μ he hx hy
  · obtain ⟨es, N, x, y, he, hx, hy, e0, em⟩ := hm G w hw t ht d (not_exists.1 hdt) hc h0
    intro m m0 m1
    obtain ⟨ν, μ, h⟩ := em m m0 m1
    rw [e0, h]; exact hI es N x y ν μ he hx hy

/-- Four vertices containing `T`, with a given one of them in front. -/
theorem exists_frame (T : Finset V) (hT : T.card ≤ 4) (h4 : 4 ≤ Fintype.card V) (c : V) (hc : c ∈ T) :
    ∃ t : Fin 4 → V, Function.Injective t ∧ t 0 = c ∧ T ⊆ univ.image t := by
  obtain ⟨S, hTS, hS⟩ := Finset.exists_superset_card_eq hT h4
  let φ : Fin 4 ≃ S := (Fintype.equivFinOfCardEq (by simpa using hS)).symm
  let i := φ.symm ⟨c, hTS hc⟩
  refine ⟨fun j => (φ (Equiv.swap 0 i j) : V), ?_, ?_, ?_⟩
  · intro a b h; exact (Equiv.swap 0 i).injective (φ.injective (Subtype.ext h))
  · simp [i]
  · intro v hv
    exact mem_image.2 ⟨Equiv.swap 0 i (φ.symm ⟨v, hTS hv⟩), mem_univ _, by simp⟩
end

theorem link_symm' {V : Type u} {E : Type v} (G : Network V E) {g : E} {x y : V} (h : Link G g x y) : Link G g y x := h.symm

/-- Theorem 1.2 from the statements of the steps. The cover is used to find an end of `e` in `T` and to cover the edges that are left
after `e`, `f` and the edges parallel to `e` are removed. -/
theorem theorem2_of (h1 : ident1_st) (h2 : ident2_st) (hE : E3_nonneg_st) (hK : psd_st) (hl : limit_st)
    (hm : model_st.{u, v}) (hp : pendant_st.{u, v}) (hs : symm_st.{u, v}) (hn : nc_of_mass_ineq_st.{u, v})
    (hpar : parallel_st.{u, v}) : Theorem2.{u, v} := by
  have hI : InnerMassIneq := hl (star_of h1 h2 hE hK)
  intro V E _ _ G w hw e f hef ⟨T, hT, hcov, hend⟩
  rw [covers_without_two] at hcov
  by_cases hnd : [G.src e, G.dst e, G.src f, G.dst f].Nodup
  swap
  · -- the two edges have a common end
    have : ∃ r, (G.src e = r ∨ G.dst e = r) ∧ (G.src f = r ∨ G.dst f = r) := by
      by_contra hno
      push Not at hno
      apply hnd
      have a := hno (G.src e) (Or.inl rfl)
      have b := hno (G.dst e) (Or.inr rfl)
      simp [G.loopless, a.1.symm, a.2.symm, b.1.symm, b.2.symm]
    obtain ⟨r, he, hf⟩ := this
    exact edge_negative_of_incident G hef he hf w hw
  apply hpar G w hw e f hnd
  have htw : ∀ g, 0 ≤ thin G w e g := fun g => by unfold thin; split_ifs <;> [exact le_rfl; exact hw g]
  apply hn G _ htw e f hnd
  set w' := del (thin G w e) e f with hw'
  have wf : w' f = 0 := by simp [w', del]
  have we : w' e = 0 := by simp [w', del, Function.update_of_ne hef]
  have wo : ∀ g, g ≠ e → g ≠ f → w' g = thin G w e g := fun g hge hgf => by
    simp [w', del, Function.update_of_ne hgf, Function.update_of_ne hge]
  have hw0 : ∀ g, 0 ≤ w' g := by
    intro g
    by_cases hgf : g = f
    · rw [hgf, wf]
    by_cases hge : g = e
    · rw [hge, we]
    rw [wo g hge hgf]; exact htw g
  have hpl : ∀ g, Link G g (G.src e) (G.dst e) → w' g = 0 := by
    intro g hg
    by_cases hgf : g = f
    · rw [hgf, wf]
    by_cases hge : g = e
    · rw [hge, we]
    rw [wo g hge hgf]; simp [thin, hge, hg]
  have hcov' : ∀ t : Fin 4 → V, T ⊆ univ.image t → ∀ g, 0 < w' g → (∃ i, t i = G.src g) ∨ ∃ i, t i = G.dst g := by
    intro t hS g hg
    have hgf : g ≠ f := by rintro rfl; exact absurd wf hg.ne'
    have hge : g ≠ e := by rintro rfl; exact absurd we hg.ne'
    have : 0 < w g := by
      rw [wo g hge hgf] at hg; unfold thin at hg
      split_ifs at hg <;> [exact absurd hg (lt_irrefl _); exact hg]
    exact (hcov g hge hgf this).imp (fun h => by simpa using hS h) (fun h => by simpa using hS h)
  have h4 : 4 ≤ Fintype.card V := by
    have := List.Nodup.length_le_card hnd
    simpa using this
  rcases hend with hc | hc
  · obtain ⟨t, ht, t0, hTt⟩ := exists_frame T hT h4 _ hc
    rw [← t0]
    exact mass_ineq_of_cover hI hm hp G w' hw0 t ht (hcov' _ hTt) _ (by rw [t0]; exact G.loopless e) (by rw [t0]; exact hpl)
  · obtain ⟨t, ht, t0, hTt⟩ := exists_frame T hT h4 _ hc
    apply hs
    rw [← t0]
    exact mass_ineq_of_cover hI hm hp G w' hw0 t ht (hcov' _ hTt) _ (by rw [t0]; exact (G.loopless e).symm)
      (by rw [t0]; exact fun g hg => hpl g (link_symm' G hg))

/-! ## Consequences of Theorem 1.2 -/

section
variable {V : Type u} {E : Type v} [Fintype E]

theorem nc_comm (G : Network V E) (w : E → ℝ) (e f : E) : NC G w e f ↔ NC G w f e := by
  unfold NC
  rw [mul_comm]
  simp only [and_comm]

theorem nc_of_weight_zero (G : Network V E) (w : E → ℝ) (hw : ∀ g, 0 ≤ w g) {e f : E} (hef : e ≠ f) (h0 : w e = 0) :
    NC G w e f := by
  unfold NC
  rw [edge_joint_eq_zero G w hw hef (Or.inl h0)]
  exact mul_nonneg (prob_nonneg G w hw _) (prob_nonneg G w hw _)
end

/-- The reading of the paper, where the cover also meets the edges of weight 0. -/
theorem theorem2AllEdges_of (h : Theorem2.{u, v}) : Theorem2AllEdges.{u, v} := by
  intro V E _ _ G w hw e f hef ⟨T, hT, hcov, hend⟩
  exact h G w hw e f hef ⟨T, hT, (covers_without_two G w e f T).2 fun g he hf _ => hcov g he hf, hend⟩

/-- Corollary 1.3 (a). If `e` has weight 0, the cover need not contain an end of it, and the inequality is trivial. -/
theorem corollaryA_of (h : Theorem2.{u, v}) : CorollaryA.{u, v} := by
  intro V E _ _ G w hw f ⟨T, hT, hcov⟩ e hef
  rw [covers_without_one] at hcov
  rcases (hw e).eq_or_lt with h0 | hpos
  · exact nc_of_weight_zero G w hw hef h0.symm
  · exact h G w hw e f hef ⟨T, hT, (covers_without_two G w e f T).2 fun g _ hf hg => hcov g hf hg, hcov e hef hpos⟩

/-- The converse: Corollary 1.3 (a) is Theorem 1.2 in other words. -/
theorem theorem2_of_corollaryA (h : CorollaryA.{u, v}) : Theorem2.{u, v} := by
  intro V E _ _ G w hw e f hef ⟨T, hT, hcov, hend⟩
  rw [covers_without_two] at hcov
  refine h G w hw f ⟨T, hT, (covers_without_one G w f T).2 fun g hf hg => ?_⟩ e hef
  by_cases he : g = e
  · rw [he]; exact hend
  · exact hcov g he hf hg

/-- Corollary 1.3 (b): add an end of `e` to the cover. -/
theorem corollaryB_of (h : Theorem2.{u, v}) : CorollaryB.{u, v} := by
  intro V E _ _ G w hw e f hef ⟨T, hT, hcov⟩
  rw [covers_without_two] at hcov
  refine h G w hw e f hef ⟨insert (G.src e) T, (card_insert_le _ _).trans (by omega), ?_, Or.inl (mem_insert_self _ _)⟩
  exact (covers_without_two G w e f _).2 fun g he hf hg =>
    (hcov g he hf hg).imp (fun h => mem_insert_of_mem h) (fun h => mem_insert_of_mem h)

/-- Theorem 1.1 from Corollary 1.3 (a). -/
theorem theorem1_of_corollaryA (h : CorollaryA.{u, v}) : Theorem1.{u, v} := by
  intro V E _ _ G w hw T hT hcov e f hef
  exact h G w hw f ⟨T, hT, (covers_without_one G w f T).2 fun g _ hg => hcov g hg⟩ e hef

theorem theorem1_of (h : Theorem2.{u, v}) : Theorem1.{u, v} :=
  theorem1_of_corollaryA (corollaryA_of h)

end CoverFour
