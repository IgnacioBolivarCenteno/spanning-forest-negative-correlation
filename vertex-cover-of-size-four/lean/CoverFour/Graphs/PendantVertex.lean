import CoverFour.Statements

/-!
# The pendant vertex (Lemma 2.3, with a new edge of weight 1)
-/

open ForestCorrelations Finset
open scoped Classical

namespace CoverFour
universe u v

namespace PendantEdge

/-! ## A network inside a larger one -/

section Embed
universe u₁ v₁ u₂ v₂
variable {V₁ : Type u₁} {E₁ : Type v₁} {V₂ : Type u₂} {E₂ : Type v₂}
  (K : Network V₁ E₁) (H : Network V₂ E₂) (φ : E₁ ↪ E₂) (ψ : V₁ → V₂)

variable (hψ : Function.Injective ψ)
include hψ

theorem conn_out (hs : ∀ g, H.src (φ g) = ψ (K.src g)) (hd : ∀ g, H.dst (φ g) = ψ (K.dst g)) (F : Finset E₁)
    {a b : V₂} (h : Conn H (F.map φ) a b) : a = b ∨ ∃ x y, a = ψ x ∧ b = ψ y ∧ Conn K F x y := by
  induction h with
  | rel a b h =>
    obtain ⟨e, he, hl⟩ := h
    obtain ⟨g, hg, rfl⟩ := mem_map.1 he
    right
    rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨_, _, by rw [← h1, hs], by rw [← h2, hd], conn_of_mem K hg⟩
    · exact ⟨_, _, by rw [← h2, hd], by rw [← h1, hs], conn_symm K (conn_of_mem K hg)⟩
  | refl a => exact Or.inl rfl
  | symm a b _ ih =>
    rcases ih with rfl | ⟨x, y, h1, h2, h3⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨y, x, h2, h1, conn_symm K h3⟩
  | trans a b c h1 h2 ih1 ih2 =>
    rcases ih1 with rfl | ⟨x, y, e1, e2, e3⟩
    · exact ih2
    rcases ih2 with rfl | ⟨x', y', e1', e2', e3'⟩
    · exact Or.inr ⟨x, y, e1, e2, e3⟩
    · have hy : y = x' := hψ (e2.symm.trans e1')
      subst hy
      exact Or.inr ⟨x, y', e1, e2', conn_trans K e3 e3'⟩

theorem conn_map (hs : ∀ g, H.src (φ g) = ψ (K.src g)) (hd : ∀ g, H.dst (φ g) = ψ (K.dst g)) (F : Finset E₁)
    (x y : V₁) : Conn H (F.map φ) (ψ x) (ψ y) ↔ Conn K F x y := by
  constructor
  · intro h
    rcases conn_out K H φ ψ hψ hs hd F h with h | ⟨x', y', h1, h2, h3⟩
    · rw [hψ h]; exact conn_refl K F y
    · rw [hψ h1, hψ h2]; exact h3
  · intro h
    induction h with
    | rel a b h =>
      obtain ⟨e, he, hl⟩ := h
      refine Relation.EqvGen.rel _ _ ⟨φ e, mem_map_of_mem φ he, ?_⟩
      unfold Link at hl ⊢
      rw [hs, hd]
      exact hl.imp (fun h => ⟨congrArg ψ h.1, congrArg ψ h.2⟩) (fun h => ⟨congrArg ψ h.1, congrArg ψ h.2⟩)
    | refl a => exact conn_refl H _ _
    | symm a b _ ih => exact conn_symm H ih
    | trans a b c _ _ ih1 ih2 => exact conn_trans H ih1 ih2

theorem forest_map (hs : ∀ g, H.src (φ g) = ψ (K.src g)) (hd : ∀ g, H.dst (φ g) = ψ (K.dst g)) (F : Finset E₁) :
    IsForest H (F.map φ) ↔ IsForest K F := by
  unfold IsForest
  simp only [mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun g _ => ?_
  rw [← map_erase, hs, hd, conn_map K H φ ψ hψ hs hd]

theorem massOn_map (hs : ∀ g, H.src (φ g) = ψ (K.src g)) (hd : ∀ g, H.dst (φ g) = ψ (K.dst g)) (w : E₂ → ℝ)
    (L : Finset E₁) (A : Finset E₂ → Prop) :
    massOn H w (L.map φ) A = massOn K (fun g => w (φ g)) L (fun F => A (F.map φ)) := by
  unfold massOn
  symm
  refine sum_bij (fun F _ => F.map φ) (fun F hF => ?_) (fun F _ F' _ h => map_injective φ h) (fun F hF => ?_)
    fun F _ => ?_
  · exact mem_powerset.2 (map_subset_map.2 (mem_powerset.1 hF))
  · obtain ⟨F', h1, h2⟩ := subset_map_iff.1 (mem_powerset.1 hF)
    exact ⟨F', mem_powerset.2 h1, h2.symm⟩
  · rw [forest_map K H φ ψ hψ hs hd, prod_map]
end Embed

/-! ## The graph with the pendant edge -/

section
variable {V : Type u} {E : Type v}

/-- `insert` with the classical decidable equality, as in the general lemmas. -/
noncomputable def ins {α : Type*} (e : α) (F : Finset α) : Finset α := insert e F

theorem mem_ins {α : Type*} {e a : α} {F : Finset α} : a ∈ ins e F ↔ a = e ∨ a ∈ F := by unfold ins; exact mem_insert

def ph : E ⊕ V ↪ Option E ⊕ Option V := Function.Embedding.sumMap Function.Embedding.some Function.Embedding.some
def ps : Option V → Option (Option V) := Option.map some

theorem ps_inj : Function.Injective (ps (V := V)) := Option.map_injective (Option.some_injective V)

theorem h_src (G : Network V E) (d : V) (g : E ⊕ V) : (ghost (pend G d)).src (ph g) = ps ((ghost G).src g) := by
  rcases g with g | v <;> rfl
theorem h_dst (G : Network V E) (d : V) (g : E ⊕ V) : (ghost (pend G d)).dst (ph g) = ps ((ghost G).dst g) := by
  rcases g with g | v <;> rfl

theorem ps_ne (x : Option V) : ps x ≠ some none := by rcases x with _ | x <;> simp [ps]

variable (G : Network V E) (c d : V) (F : Finset (E ⊕ V))

theorem conn_ps (x y : Option V) : Conn (ghost (pend G d)) (F.map ph) (ps x) (ps y) ↔ Conn (ghost G) F x y :=
  conn_map _ _ _ _ ps_inj (h_src G d) (h_dst G d) F x y

/-- The new vertex is isolated without the new edge. -/
theorem not_conn (x : Option V) : ¬ Conn (ghost (pend G d)) (F.map ph) (ps x) (some none) := by
  intro h
  rcases conn_out _ _ _ _ ps_inj (h_src G d) (h_dst G d) F h with h | ⟨_, y, _, h, _⟩
  · exact ps_ne x h
  · exact ps_ne y h.symm

/-- With the new edge the new vertex is connected to the same vertices as `d`. -/
theorem conn_new (x : Option V) : Conn (ghost (pend G d)) (ins (Sum.inl none) (F.map ph)) (ps x) (some none) ↔
    Conn (ghost G) F x (some d) := by
  rw [ins, conn_insert]
  have h1 := not_conn G d F x
  have h2 : Conn (ghost (pend G d)) (F.map ph) (ps x) (some (some d)) ↔ Conn (ghost G) F x (some d) :=
    conn_ps G d F x (some d)
  change (Conn _ _ _ _ ∨ (Conn _ _ _ (some (some d)) ∧ Conn _ _ (some none) (some none)) ∨
    (Conn _ _ _ (some none) ∧ Conn _ _ (some (some d)) _)) ↔ _
  rw [h2]
  have h3 := conn_refl (ghost (pend G d)) (F.map ph) (some none)
  tauto

theorem conn_old (x y : Option V) : Conn (ghost (pend G d)) (ins (Sum.inl none) (F.map ph)) (ps x) (ps y) ↔
    Conn (ghost G) F x y := by
  rw [ins, conn_insert]
  have h1 := not_conn G d F x
  have h2 : ¬ Conn (ghost (pend G d)) (F.map ph) (some none) (ps y) := fun h => not_conn G d F y (conn_symm _ h)
  change (Conn _ _ _ _ ∨ (Conn _ _ _ (some (some d)) ∧ Conn _ _ (some none) _) ∨
    (Conn _ _ _ (some none) ∧ Conn _ _ (some (some d)) _)) ↔ _
  rw [conn_ps]
  tauto

/-- The partition of `{c, d', g}` with the new edge is that of `{c, d, g}`. -/
theorem evt_new (k : Fin 5) : evt (pend G d) (some c) none k (ins (Sum.inl none) (F.map ph)) ↔ evt G c d k F := by
  have h1 : Conn (ghost (pend G d)) (ins (Sum.inl none) (F.map ph)) (some (some c)) (some none) ↔ _ :=
    conn_new G d F (some c)
  have h2 : Conn (ghost (pend G d)) (ins (Sum.inl none) (F.map ph)) (some (some c)) none ↔ _ :=
    conn_old G d F (some c) none
  have h3 : Conn (ghost (pend G d)) (ins (Sum.inl none) (F.map ph)) (some none) none ↔
      Conn (ghost G) F (some d) none :=
    ⟨fun h => conn_symm _ ((conn_new G d F none).1 (conn_symm _ h)),
      fun h => conn_symm _ ((conn_new G d F none).2 (conn_symm _ h))⟩
  unfold evt
  simp only [h1, h2, h3]

/-- The partition without the new edge. -/
theorem evt_old (k : Fin 5) : evt (pend G d) (some c) none k (F.map ph) ↔
    match k with
    | 0 => ¬ Conn (ghost G) F (some c) none
    | 2 => Conn (ghost G) F (some c) none
    | _ => False := by
  have h1 : ¬ Conn (ghost (pend G d)) (F.map ph) (some (some c)) (some none) := not_conn G d F (some c)
  have h2 : Conn (ghost (pend G d)) (F.map ph) (some (some c)) none ↔ _ := conn_ps G d F (some c) none
  have h3 : ¬ Conn (ghost (pend G d)) (F.map ph) (some none) none := fun h => not_conn G d F none (conn_symm _ h)
  unfold evt
  fin_cases k <;> simp [h1, h2, h3]
end

section
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ) (c d : V) (m : V → ℝ)

theorem mass_pend (A : Finset (Option E ⊕ Option V) → Prop) :
    mass (ghost (pend G d)) (Sum.elim (fun e => e.elim 1 w) (fun o => o.elim 0 m)) A =
      mass (ghost G) (Sum.elim w m) (fun F => A (F.map ph))
        + mass (ghost G) (Sum.elim w m) (fun F => A (ins (Sum.inl none) (F.map ph))) := by
  have hw : (fun g => (Sum.elim (fun e : Option E => e.elim 1 w) (fun o : Option V => o.elim 0 m)) (ph g))
      = Sum.elim w m := by
    funext g; rcases g with g | v <;> rfl
  have hn : (Sum.inl none : Option E ⊕ Option V) ∉ (univ : Finset (E ⊕ V)).map ph := by
    intro h
    obtain ⟨g, _, hg⟩ := mem_map.1 h
    rcases g with g | v <;> cases hg
  rw [← massOn_eq_mass_of_zero_outside _ _ (ins (Sum.inl none) ((univ : Finset (E ⊕ V)).map ph)) A, ins, massOn_insert _ _ _ _ hn,
    massOn_map _ _ _ _ ps_inj (h_src G d) (h_dst G d), massOn_map _ _ _ _ ps_inj (h_src G d) (h_dst G d), hw,
    massOn_univ, massOn_univ]
  · congr 1
    change (1 : ℝ) * _ = _
    rw [one_mul]
    exact mass_congr _ _ _ _ fun F _ => and_iff_right (not_conn G d F (some d))
  · rintro ((_ | g) | (_ | v)) hg
    · exact absurd (mem_ins.2 (Or.inl rfl)) hg
    · exact absurd (mem_ins.2 (Or.inr (mem_map.2 ⟨Sum.inl g, mem_univ _, rfl⟩))) hg
    · rfl
    · exact absurd (mem_ins.2 (Or.inr (mem_map.2 ⟨Sum.inr v, mem_univ _, rfl⟩))) hg

/-- The five partition sums with the pendant edge. -/
theorem PG_pend : PG (pend G d) (fun e => e.elim 1 w) (some c) none (fun o => o.elim 0 m) =
    ![2 * PG G w c d m 0 + PG G w c d m 1 + PG G w c d m 3, PG G w c d m 1,
      2 * PG G w c d m 2 + PG G w c d m 4, PG G w c d m 3, PG G w c d m 4] := by
  have t1 : ∀ F, Conn (ghost G) F (some c) (some d) → Conn (ghost G) F (some d) none → Conn (ghost G) F (some c) none :=
    fun F => conn_trans _
  have t2 : ∀ F, Conn (ghost G) F (some c) none → Conn (ghost G) F (some d) none → Conn (ghost G) F (some c) (some d) :=
    fun F h h' => conn_trans _ h (conn_symm _ h')
  have a : ∀ k, PG (pend G d) (fun e => e.elim 1 w) (some c) none (fun o => o.elim 0 m) k =
      mass (ghost G) (Sum.elim w m) (fun F => match k with
        | 0 => ¬ Conn (ghost G) F (some c) none
        | 2 => Conn (ghost G) F (some c) none
        | _ => False) + PG G w c d m k := by
    intro k
    unfold PG
    rw [mass_pend]
    congr 1
    · exact mass_congr _ _ _ _ fun F _ => evt_old G c d F k
    · exact mass_congr _ _ _ _ fun F _ => evt_new G c d F k
  have z : mass (ghost G) (Sum.elim w m) (fun _ => False) = 0 := by simp [mass]
  have b0 : mass (ghost G) (Sum.elim w m) (fun F => ¬ Conn (ghost G) F (some c) none) =
      PG G w c d m 0 + (PG G w c d m 1 + PG G w c d m 3) := by
    unfold PG
    rw [← mass_or_disjoint, ← mass_or_disjoint]
    · refine mass_congr _ _ _ _ fun F _ => ?_
      have := t1 F; have := t2 F
      simp only [evt]; tauto
    · intro F _ h h'; simp only [evt] at h h'; tauto
    · intro F _ h h'; simp only [evt] at h h'; tauto
  have b2 : mass (ghost G) (Sum.elim w m) (fun F => Conn (ghost G) F (some c) none) =
      PG G w c d m 2 + PG G w c d m 4 := by
    unfold PG
    rw [← mass_or_disjoint]
    · refine mass_congr _ _ _ _ fun F _ => ?_
      simp only [evt]; tauto
    · intro F _ h h'; simp only [evt] at h h'; tauto
  funext k
  rw [a k]
  fin_cases k
  · change mass _ _ (fun F => ¬ Conn (ghost G) F (some c) none) + PG G w c d m 0 = 2 * PG G w c d m 0 + PG G w c d m 1 + PG G w c d m 3
    rw [b0]; ring
  · change mass _ _ (fun _ => False) + PG G w c d m 1 = PG G w c d m 1
    rw [z, zero_add]
  · change mass _ _ (fun F => Conn (ghost G) F (some c) none) + PG G w c d m 2 = 2 * PG G w c d m 2 + PG G w c d m 4
    rw [b2]; ring
  · change mass _ _ (fun _ => False) + PG G w c d m 3 = PG G w c d m 3
    rw [z, zero_add]
  · change mass _ _ (fun _ => False) + PG G w c d m 4 = PG G w c d m 4
    rw [z, zero_add]
end
end PendantEdge

theorem pendant_pf : pendant_st.{u, v} := by
  intro V E _ _ G w _ c d _ h m hc hd
  have := h (fun o => o.elim 0 m) hc rfl
  have e0 : (0 : Option V → ℝ) = fun o => o.elim 0 (0 : V → ℝ) := by funext o; cases o <;> rfl
  rw [e0, PendantEdge.PG_pend, PendantEdge.PG_pend] at this
  simp only [Fd, Zf, Rf] at this ⊢
  simp only [Matrix.cons_val] at this
  linarith

end CoverFour
