import CoverFour.Statements

/-!
# Edges parallel to `e` may be left out; the inequality with masses is symmetric in `c` and `d`
-/

open ForestCorrelations Finset
open scoped Classical

namespace CoverFour
universe u v

namespace ParallelEdges
variable {V : Type u} {E : Type v}

theorem massOn_congr (G : Network V E) {w w' : E → ℝ} {L : Finset E} {A B : Finset E → Prop}
    (hw : ∀ g ∈ L, w g = w' g) (h : ∀ F ⊆ L, IsForest G F → (A F ↔ B F)) : massOn G w L A = massOn G w' L B := by
  unfold massOn
  refine sum_congr rfl fun F hF => ?_
  rw [mem_powerset] at hF
  by_cases hf : IsForest G F
  · simp only [hf, true_and, h F hF hf, prod_congr rfl fun g hg => hw g (hF hg)]
  · simp [hf]

theorem massOn_false (G : Network V E) (w : E → ℝ) (L : Finset E) {A : Finset E → Prop}
    (h : ∀ F ⊆ L, ¬ A F) : massOn G w L A = 0 := by
  unfold massOn
  exact sum_eq_zero fun F hF => by simp [h F (mem_powerset.1 hF)]

theorem conn_link (G : Network V E) {F : Finset E} {g : E} {x y : V} (h : Link G g x y) :
    Conn G F (G.src g) (G.dst g) ↔ Conn G F x y := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Iff.rfl
  · exact ⟨conn_symm G, conn_symm G⟩

section
variable [Fintype E] (G : Network V E) (w : E → ℝ) (e g : E)

/-- The labels other than `e` and `g`. -/
noncomputable def oth : Finset E := (univ.erase g).erase e

/-- Forests without `e` and `g` in which the ends of `e` are separated. -/
noncomputable def M1 (A : Finset E → Prop) : ℝ :=
  massOn G w (oth e g) fun F => ¬ Conn G F (G.src e) (G.dst e) ∧ A F

variable {e g}

theorem split_two (hge : g ≠ e) (hg : Link G g (G.src e) (G.dst e)) (A : Finset E → Prop) :
    mass G w A = massOn G w (oth e g) A + w e * M1 G w e g (fun F => A (insert e F))
      + w g * M1 G w e g (fun F => A (insert g F)) := by
  have he : e ∉ oth e g := by simp [oth]
  have hg' : g ∉ insert e (oth e g) := by simp [oth, hge]
  have hu : (univ : Finset E) = insert g (insert e (oth e g)) := by
    unfold oth
    rw [insert_erase (by simp [hge.symm]), insert_erase (mem_univ _)]
  rw [← massOn_univ, hu, massOn_insert G w _ _ hg', massOn_insert G w _ _ he, massOn_insert G w _ _ he]
  have h0 : massOn G w (oth e g) (fun F => ¬ Conn G F (G.src e) (G.dst e) ∧
      ¬ Conn G (insert e F) (G.src g) (G.dst g) ∧ A (insert g (insert e F))) = 0 :=
    massOn_false G w _ fun F _ h => h.2.1 ((conn_link G hg).2 (conn_of_mem G (mem_insert_self e F)))
  rw [h0]
  have h1 : massOn G w (oth e g) (fun F => ¬ Conn G F (G.src g) (G.dst g) ∧ A (insert g F))
      = M1 G w e g (fun F => A (insert g F)) :=
    massOn_congr G (fun _ _ => rfl) fun F _ _ => by rw [conn_link G hg]
  rw [h1]
  unfold M1
  ring

theorem M1_congr {w' : E → ℝ} (h : ∀ k, k ≠ g → w k = w' k) {A B : Finset E → Prop}
    (hAB : ∀ F ⊆ oth e g, A F ↔ B F) : M1 G w e g A = M1 G w' e g B :=
  massOn_congr G (fun k hk => h k (by simp only [oth, mem_erase] at hk; exact hk.2.1))
    fun F hF _ => by rw [hAB F hF]

/-- The four masses, for weights that agree with `w` except at `g`. -/
theorem masses {w' : E → ℝ} (h : ∀ k, k ≠ g → w' k = w k) {f : E} (hge : g ≠ e) (hfe : f ≠ e) (hfg : f ≠ g)
    (hg : Link G g (G.src e) (G.dst e)) :
    mass G w' (fun _ => True) = massOn G w (oth e g) (fun _ => True) + (w e + w' g) * M1 G w e g (fun _ => True) ∧
    mass G w' (fun F => e ∈ F) = w e * M1 G w e g (fun _ => True) ∧
    mass G w' (fun F => f ∈ F) = massOn G w (oth e g) (fun F => f ∈ F) + (w e + w' g) * M1 G w e g (fun F => f ∈ F) ∧
    mass G w' (fun F => e ∈ F ∧ f ∈ F) = w e * M1 G w e g (fun F => f ∈ F) := by
  have hn : ∀ F ⊆ oth e g, e ∉ F := fun F hF h => by have := hF h; simp [oth] at this
  have h0 : ∀ A, massOn G w' (oth e g) A = massOn G w (oth e g) A := fun A =>
    massOn_congr G (fun k hk => h k (by simp only [oth, mem_erase] at hk; exact hk.2.1)) fun F _ _ => Iff.rfl
  have hz : M1 G w' e g (fun _ => False) = 0 := massOn_false G w' _ fun F _ h => h.2
  have hwe : w' e = w e := h e hge.symm
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [split_two G w' hge hg, h0, hwe]
  · rw [M1_congr G w' h fun F _ => Iff.rfl]; ring
  · rw [M1_congr G w' (B := fun _ => True) h fun F _ => by simp,
      M1_congr G w' (w' := w') (B := fun _ => False) (fun _ _ => rfl) fun F hF => by simp [hge.symm, hn F hF], hz,
      massOn_false G w _ hn]
    ring
  · rw [M1_congr G w' (B := fun F => f ∈ F) h fun F _ => by simp [hfe],
      M1_congr G w' (B := fun F => f ∈ F) h fun F hF => by simp [hfg]]
    ring
  · rw [M1_congr G w' (B := fun F => f ∈ F) h fun F _ => by simp [hfe],
      M1_congr G w' (w' := w') (B := fun _ => False) (fun _ _ => rfl) fun F hF => by simp [hge.symm, hn F hF], hz,
      massOn_false G w _ fun F hF h => hn F hF h.1]
    ring
end

theorem nc_iff [Fintype E] (G : Network V E) (w : E → ℝ) (hw : ∀ g, 0 ≤ w g) (e f : E) :
    NC G w e f ↔ mass G w (fun F => e ∈ F ∧ f ∈ F) * mass G w (fun _ => True)
      ≤ mass G w (fun F => e ∈ F) * mass G w (fun F => f ∈ F) := by
  have hZ := total_mass_pos G w hw
  unfold NC prob
  rw [div_mul_div_comm, div_le_div_iff₀ hZ (mul_pos hZ hZ), ← mul_assoc]
  exact mul_le_mul_iff_left₀ hZ

/-- One edge parallel to `e` left out. -/
theorem step [Fintype E] (G : Network V E) (w : E → ℝ) (hw : ∀ g, 0 ≤ w g) {e f g : E} (hge : g ≠ e) (hfe : f ≠ e)
    (hfg : f ≠ g) (hg : Link G g (G.src e) (G.dst e)) (h : NC G (Function.update w g 0) e f) : NC G w e f := by
  have hw' : ∀ k, 0 ≤ Function.update w g 0 k := fun k => by
    by_cases hk : k = g
    · subst hk; simp
    · rw [Function.update_of_ne hk]; exact hw k
  rw [nc_iff G _ hw'] at h
  rw [nc_iff G _ hw]
  obtain ⟨a1, a2, a3, a4⟩ := masses G w (w' := w) (fun _ _ => rfl) hge hfe hfg hg
  obtain ⟨b1, b2, b3, b4⟩ := masses G w (w' := Function.update w g 0) (fun k hk => Function.update_of_ne hk _ _)
    hge hfe hfg hg
  rw [Function.update_self] at b1 b3
  rw [b1, b2, b3, b4] at h
  rw [a1, a2, a3, a4]
  linarith

theorem many [Fintype E] (G : Network V E) (w : E → ℝ) (hw : ∀ g, 0 ≤ w g) {e f : E} (hfe : f ≠ e) (S : Finset E) :
    (∀ g ∈ S, g ≠ e ∧ f ≠ g ∧ Link G g (G.src e) (G.dst e)) → NC G (fun g => if g ∈ S then 0 else w g) e f →
      NC G w e f := by
  induction S using Finset.induction_on with
  | empty => intro _ h; simpa using h
  | insert g S hgS ih =>
    intro hS h
    refine ih (fun k hk => hS k (mem_insert_of_mem hk)) ?_
    obtain ⟨h1, h2, h3⟩ := hS g (mem_insert_self _ _)
    refine step G _ (fun k => by split_ifs <;> [exact le_rfl; exact hw k]) h1 hfe h2 h3 ?_
    convert h using 1
    funext k
    by_cases hk : k = g
    · subst hk; simp
    · simp [hk]

/-! ## Symmetry -/

theorem PG_swap [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ) (c d : V) (m : V → ℝ) :
    PG G w d c m = ![PG G w c d m 0, PG G w c d m 1, PG G w c d m 3, PG G w c d m 2, PG G w c d m 4] := by
  have s : ∀ F, Conn (ghost G) F (some d) (some c) ↔ Conn (ghost G) F (some c) (some d) :=
    fun F => ⟨conn_symm _, conn_symm _⟩
  have t : ∀ F, Conn (ghost G) F (some c) (some d) →
      (Conn (ghost G) F (some d) none ↔ Conn (ghost G) F (some c) none) :=
    fun F h => ⟨conn_trans _ h, conn_trans _ (conn_symm _ h)⟩
  funext k
  fin_cases k <;> refine mass_congr _ _ _ _ fun F _ => ?_ <;> simp only [evt] <;> rw [s F] <;>
    have := t F <;> tauto
end ParallelEdges

theorem parallel_pf : parallel_st.{u, v} := by
  intro V E _ _ G w hw e f hnd h
  have hd : G.src e ≠ G.src f ∧ G.src e ≠ G.dst f ∧ G.dst e ≠ G.src f ∧ G.dst e ≠ G.dst f := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    tauto
  have hfe : f ≠ e := by rintro rfl; exact hd.1 rfl
  refine ParallelEdges.many G w hw hfe (univ.filter fun g => g ≠ e ∧ Link G g (G.src e) (G.dst e)) (fun g hg => ?_) ?_
  · obtain ⟨h1, h2⟩ := (mem_filter.1 hg).2
    refine ⟨h1, ?_, h2⟩
    rintro rfl
    rcases h2 with h2 | h2
    · exact hd.1 h2.1.symm
    · exact hd.2.1 h2.2.symm
  · convert h using 1
    funext g
    simp only [thin, mem_filter, mem_univ, true_and]

theorem symm_pf : symm_st.{u, v} := by
  intro V E _ _ G w c d h m hd hc
  have := h m hc hd
  rw [ParallelEdges.PG_swap G w c d 0, ParallelEdges.PG_swap G w c d m]
  simp only [Fd, Zf, Rf] at this ⊢
  simp only [Matrix.cons_val]
  linarith

end CoverFour
