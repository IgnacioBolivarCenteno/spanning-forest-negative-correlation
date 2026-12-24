import ThreeGaps.Statement
import ThreeGaps.Forest
import ForestCorrelations.Forest.MassInsertion

/-!
# Proofs of the statements

`theorem1` translates "both edges can be added" into connections in `F`; `theorem1_edges` removes the
two edges from the forests that contain them.
-/

noncomputable section
open ForestCorrelations
open scoped Classical
namespace ThreeGaps
universe u v
variable {V : Type u} {E : Type v} (G : Network V E)

/-- Connection after one new edge, in terms of `F`. -/
lemma connWith_iff (F : Finset E) (k l i j : V) : ConnWith G F k l i j ↔
    Conn G F i j ∨ (Conn G F i k ∧ Conn G F l j) ∨ (Conn G F i l ∧ Conn G F k j) := by
  have s : ∀ {x y}, Conn G F x y → Conn G F y x := fun h => conn_symm G h
  have t : ∀ {x y z}, Conn G F x y → Conn G F y z → Conn G F x z := fun h h' => conn_trans G h h'
  constructor
  · intro h
    induction h with
    | rel x y h =>
        rcases h with h | ⟨rfl, rfl⟩
        · exact Or.inl (Relation.EqvGen.rel _ _ h)
        · exact Or.inr (Or.inl ⟨conn_refl G F _, conn_refl G F _⟩)
    | refl x => exact Or.inl (conn_refl G F x)
    | symm x y _ ih =>
        rcases ih with h | ⟨h, h'⟩ | ⟨h, h'⟩
        · exact Or.inl (s h)
        · exact Or.inr (Or.inr ⟨s h', s h⟩)
        · exact Or.inr (Or.inl ⟨s h', s h⟩)
    | trans x y z _ _ ih₁ ih₂ =>
        rcases ih₁ with h | ⟨h, h'⟩ | ⟨h, h'⟩ <;> rcases ih₂ with g | ⟨g, g'⟩ | ⟨g, g'⟩
        · exact Or.inl (t h g)
        · exact Or.inr (Or.inl ⟨t h g, g'⟩)
        · exact Or.inr (Or.inr ⟨t h g, g'⟩)
        · exact Or.inr (Or.inl ⟨h, t h' g⟩)
        · exact Or.inr (Or.inl ⟨h, g'⟩)
        · exact Or.inl (t h g')
        · exact Or.inr (Or.inr ⟨h, t h' g⟩)
        · exact Or.inl (t h g')
        · exact Or.inr (Or.inr ⟨h, g'⟩)
  · have up : ∀ {x y}, Conn G F x y → ConnWith G F k l x y := fun h =>
      Relation.EqvGen.mono (fun _ _ h => Or.inl h) _ _ h
    have new : ConnWith G F k l k l := Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩)
    rintro (h | ⟨h, h'⟩ | ⟨h, h'⟩)
    · exact up h
    · exact Relation.EqvGen.trans _ _ _ (up h) (Relation.EqvGen.trans _ _ _ new (up h'))
    · exact Relation.EqvGen.trans _ _ _ (up h)
        (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ new) (up h'))

lemma canAddBoth_iff (F : Finset E) (i j k l : V) : CanAddBoth G F i j k l ↔
    ¬ Conn G F i j ∧ ¬ Conn G F k l ∧ ¬ (Conn G F i k ∧ Conn G F j l) ∧
      ¬ (Conn G F i l ∧ Conn G F j k) := by
  have s : ∀ {x y}, Conn G F x y ↔ Conn G F y x := ⟨fun h => conn_symm G h, fun h => conn_symm G h⟩
  rw [CanAddBoth, connWith_iff, s (x := k) (y := i), s (x := k) (y := j)]
  tauto

lemma conn_link {F : Finset E} {e : E} {i j : V} (h : Link G e i j) :
    Conn G F (G.src e) (G.dst e) ↔ Conn G F i j := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Iff.rfl
  · exact ⟨fun h => conn_symm G h, fun h => conn_symm G h⟩

lemma link_ne {e : E} {i j : V} (h : Link G e i j) : i ≠ j := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact G.loopless e
  · exact (G.loopless e).symm

/-- Edges between `i, j` and between `k, l` are different if `i` is not an end of the second. -/
lemma ne_of_link {e f : E} {i j k l : V} (he : Link G e i j) (hf : Link G f k l) (h1 : i ≠ k)
    (h2 : i ≠ l) : e ≠ f := by
  rintro rfl
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hf with ⟨h, h'⟩ | ⟨h, h'⟩
  exacts [h1 h, h2 h, h2 h', h1 h']

variable [Fintype E]

lemma gap_eq (w : E → ℝ) (i j k l : V) : gap G w i j k l = gapExplicit G w i j k l := by
  have h : prob G w (fun F => CanAddBoth G F i j k l) =
      addableMass G w i j k l / mass G w (fun _ => True) := by
    rw [prob, addableMass, mass_congr G w _ _ fun F _ => canAddBoth_iff G F i j k l]
  rw [gap, gapExplicit, h]

theorem theorem1 : Theorem1.{u, v} := by
  intro V E _ _ G w hw a b c d
  rw [gap_eq, gap_eq, gap_eq]
  exact sum_explicit G w hw a b c d

/-- The forests that contain the edge `e` are the forests to which `e` can be added, with `e`. -/
lemma mass_edge (w : E → ℝ) (e : E) (Q : Finset E → Prop) :
    mass G w (fun F => e ∈ F ∧ Q F) =
      w e * mass G w (fun F => ¬ Conn G F (G.src e) (G.dst e) ∧ Q (insert e F)) := by
  have he : e ∉ (Finset.univ : Finset E).erase e := Finset.notMem_erase e _
  have h := massOn_insert G w (Finset.univ.erase e) e he (fun F => e ∈ F ∧ Q F)
  rw [Finset.insert_erase (Finset.mem_univ e), massOn_univ] at h
  have h0 : massOn G w (Finset.univ.erase e) (fun F => e ∈ F ∧ Q F) = 0 :=
    Finset.sum_eq_zero fun F hF => ite_eq_right fun h' =>
      he (Finset.mem_powerset.1 hF h'.2.1)
  have h1 : massOn G w (Finset.univ.erase e)
      (fun F => ¬ Conn G F (G.src e) (G.dst e) ∧ (e ∈ insert e F ∧ Q (insert e F))) =
      mass G w (fun F => ¬ Conn G F (G.src e) (G.dst e) ∧ Q (insert e F)) := by
    have hQ : (fun F : Finset E => ¬ Conn G F (G.src e) (G.dst e) ∧ (e ∈ insert e F ∧ Q (insert e F))) =
        fun F => ¬ Conn G F (G.src e) (G.dst e) ∧ Q (insert e F) := by
      funext F; simp
    rw [← massOn_univ, hQ]
    unfold massOn
    apply Finset.sum_subset
    · exact Finset.powerset_mono.2 (Finset.erase_subset e Finset.univ)
    intro F _ hF
    have hmem : e ∈ F := by
      by_contra hn
      exact hF (Finset.mem_powerset.2 fun x hx => Finset.mem_erase.2
        ⟨fun hxe => hn (hxe ▸ hx), Finset.mem_univ x⟩)
    exact ite_eq_right fun h' => h'.2.1 (conn_of_mem G hmem)
  rw [h, h0, h1, zero_add]

/-- `P(e in F) = w_e P(i and j lie in different trees)` for an edge `e` between `i` and `j`. -/
lemma prob_edge (w : E → ℝ) {e : E} {i j : V} (h : Link G e i j) :
    prob G w (fun F => e ∈ F) = w e * prob G w (fun F => ¬ Conn G F i j) := by
  have h1 := mass_edge G w e (fun _ => True)
  simp only [and_true] at h1
  rw [prob, h1, mul_div_assoc, prob,
    mass_congr G w _ _ fun F _ => not_congr (conn_link G (F := F) h)]

/-- `P(e, f in F) = w_e w_f P(both can be added)`, for edges `e` between `i, j`, `f` between `k, l`. -/
lemma prob_two_edges (w : E → ℝ) {e f : E} (hef : e ≠ f) {i j k l : V} (he : Link G e i j)
    (hf : Link G f k l) :
    prob G w (fun F => e ∈ F ∧ f ∈ F) = w e * w f * prob G w (fun F => CanAddBoth G F i j k l) := by
  have h1 := mass_edge G w e (fun F => f ∈ F)
  have h2 := mass_edge G w f (fun F => ¬ Conn G F (G.src e) (G.dst e))
  have h3 : mass G w (fun F => ¬ Conn G F (G.src e) (G.dst e) ∧ f ∈ insert e F) =
      mass G w (fun F => f ∈ F ∧ ¬ Conn G F (G.src e) (G.dst e)) :=
    mass_congr G w _ _ fun F _ => by simp [Finset.mem_insert, hef.symm, and_comm]
  have h4 : mass G w (fun F => ¬ Conn G F (G.src f) (G.dst f) ∧
      ¬ Conn G (insert f F) (G.src e) (G.dst e)) = mass G w (fun F => CanAddBoth G F i j k l) :=
    mass_congr G w _ _ fun F _ => by
      have s : ∀ {x y}, Conn G F x y ↔ Conn G F y x :=
        ⟨fun h => conn_symm G h, fun h => conn_symm G h⟩
      rw [canAddBoth_iff, conn_link G hf, conn_link G he, conn_insert, InsertionConn]
      rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [s (x := G.dst f) (y := j), s (x := G.src f) (y := j)]; tauto
      · rw [s (x := G.dst f) (y := j), s (x := G.src f) (y := j)]; tauto
  rw [prob, h1, h3, h2, h4, prob]
  ring

lemma deficit_eq (w : E → ℝ) {e f : E} (hef : e ≠ f) {i j k l : V} (he : Link G e i j)
    (hf : Link G f k l) : deficit G w e f = w e * w f * gap G w i j k l := by
  rw [deficit, prob_edge G w he, prob_edge G w hf, prob_two_edges G w hef he hf, gap]
  ring

theorem theorem1_edges : Theorem1Edges.{u, v} := by
  intro V E _ _ G w hw a b c d e₁ f₁ e₂ f₂ e₃ f₃ he₁ hf₁ he₂ hf₂ he₃ hf₃
  have hab := link_ne G he₁
  have hac := link_ne G he₂
  have had := link_ne G he₃
  have q : ∀ {e f : E} {x : ℝ}, w e * w f * x / (w e * w f) = x := fun {e f x} =>
    mul_div_cancel_left₀ x (mul_pos (hw e) (hw f)).ne'
  rw [deficit_eq G w (ne_of_link G he₁ hf₁ hac had) he₁ hf₁,
    deficit_eq G w (ne_of_link G he₂ hf₂ hab had) he₂ hf₂,
    deficit_eq G w (ne_of_link G he₃ hf₃ hab hac) he₃ hf₃, q, q, q]
  exact theorem1 G w (fun e => (hw e).le) a b c d

theorem corollary2 : Corollary2.{u, v} := by
  intro V E _ _ G w hw a b c d e₁ f₁ e₂ f₂ e₃ f₃ he₁ hf₁ he₂ hf₂ he₃ hf₃ m h₁ h₂ h₃
  have hm : 0 < m := h₁ ▸ mul_pos (hw e₁) (hw f₁)
  have h := theorem1_edges G w hw a b c d e₁ f₁ e₂ f₂ e₃ f₃ he₁ hf₁ he₂ hf₂ he₃ hf₃
  rw [h₁, h₂, h₃, ← add_div, ← add_div, le_div_iff₀ hm] at h
  unfold deficit at h
  linarith

theorem corollary3 : Corollary3.{u, v} := by
  intro V E _ _ G w hw a b c d
  have h := theorem1 G w hw a b c d
  have p : ∀ i j, 0 ≤ pConn G w i j := fun i j => prob_nonneg G w hw _
  by_cases h1 : 0 < gap G w a b c d
  · exact Or.inl (Or.inl h1)
  by_cases h2 : 0 < gap G w a c b d
  · exact Or.inl (Or.inr (Or.inl h2))
  by_cases h3 : 0 < gap G w a d b c
  · exact Or.inl (Or.inr (Or.inr h3))
  right
  simp only [spread] at h
  set u := Real.sqrt (pConn G w a b * pConn G w c d) with hu
  set v := Real.sqrt (pConn G w a c * pConn G w b d) with hv
  set t := Real.sqrt (pConn G w a d * pConn G w b c) with ht
  have uv : u = v := by nlinarith [sq_nonneg (u - v), sq_nonneg (v - t), sq_nonneg (t - u)]
  have vt : v = t := by nlinarith [sq_nonneg (u - v), sq_nonneg (v - t), sq_nonneg (t - u)]
  have s := add_nonneg (add_nonneg (sq_nonneg (u - v)) (sq_nonneg (v - t))) (sq_nonneg (t - u))
  exact ⟨by linarith, by linarith, by linarith,
    (Real.sqrt_inj (mul_nonneg (p _ _) (p _ _)) (mul_nonneg (p _ _) (p _ _))).1 uv,
    (Real.sqrt_inj (mul_nonneg (p _ _) (p _ _)) (mul_nonneg (p _ _) (p _ _))).1 vt⟩

end ThreeGaps
