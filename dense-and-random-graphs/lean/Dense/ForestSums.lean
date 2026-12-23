import Mathlib
import ForestCorrelations.Edge.Incident

/-!
# Forest sums by recursion over a list of edges

A graph is a list of edges `(a, b, w)` (ends and weight) on a vertex type `V`. A state is a partition of `V`, given by a label for each
vertex; `mg a b σ` joins the blocks of `a` and `b`. `fs β L σ` is the sum over the forests `F ⊆ L` (after contraction of the blocks of
`σ`) of `w(F) β(σ + F)`. The last theorem says that the total weight of the forests of a `Network` is such a sum, with `β = 1`.
-/

set_option linter.deprecated false
set_option linter.unusedSectionVars false

open ForestCorrelations Finset

namespace Dense
universe u v

structure Ed (V : Type u) where
  a : V
  b : V
  w : ℝ

structure St (V : Type u) where
  l : V → V

section
variable {V : Type u} [DecidableEq V]

/-- Join the blocks of `a` and `b`. -/
def mg (a b : V) (σ : St V) : St V where
  l x := if σ.l x = σ.l b then σ.l a else σ.l x

/-- All vertices separate. -/
def st0 : St V := ⟨id⟩

def fs (β : St V → ℝ) : List (Ed V) → St V → ℝ
  | [], σ => β σ
  | e :: L, σ => fs β L σ + if σ.l e.a = σ.l e.b then 0 else e.w * fs β L (mg e.a e.b σ)

/-- `σ` on `V'` and `τ` on `V` give the same partition on `S`, along `f`. -/
def Rp {V' : Type v} (S : Set V') (f : V' → V) (σ : St V') (τ : St V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, σ.l x = σ.l y ↔ τ.l (f x) = τ.l (f y)

theorem mg_l_iff (a b : V) (σ : St V) (x y : V) :
    (mg a b σ).l x = (mg a b σ).l y ↔
      σ.l x = σ.l y ∨ (σ.l x = σ.l a ∧ σ.l b = σ.l y) ∨ (σ.l x = σ.l b ∧ σ.l a = σ.l y) := by
  simp only [mg]
  split_ifs <;> grind

theorem mg_rp {V' : Type v} [DecidableEq V'] {S : Set V'} {f : V' → V} {σ : St V'} {τ : St V} (h : Rp S f σ τ) {a b : V'}
    (ha : a ∈ S) (hb : b ∈ S) : Rp S f (mg a b σ) (mg (f a) (f b) τ) := by
  intro x hx y hy
  rw [mg_l_iff, mg_l_iff, h x hx y hy, h x hx a ha, h x hx b hb, h a ha y hy, h b hb y hy]

/-- The image of an edge under a relabelling `f`. -/
def Ed.mp {V' : Type v} (f : V' → V) (e : Ed V') : Ed V := ⟨f e.a, f e.b, e.w⟩

def one : St V → ℝ := fun _ => 1

end

open scoped Classical

section
variable {V : Type u} {E : Type v} (G : Network V E) (w : E → ℝ)

/-- The edge `g` of the network. -/
noncomputable def edg (g : E) : Ed V := ⟨G.src g, G.dst g, w g⟩

theorem isForest_mono {F F' : Finset E} (h : F ⊆ F') (hF : IsForest G F') : IsForest G F := by
  intro e he hc
  exact hF e (h he) (conn_mono G (Finset.erase_subset_erase e h) hc)

theorem mass_list (M : List E) (hM : M.Nodup) : ∀ (F0 : Finset E) (σ : St V), (∀ g ∈ M, g ∉ F0) → IsForest G F0 →
    (∀ x y, σ.l x = σ.l y ↔ Conn G F0 x y) →
    fs one (M.map (edg G w)) σ = ∑ F ∈ M.toFinset.powerset, if IsForest G (F0 ∪ F) then ∏ g ∈ F, w g else 0 := by
  induction M with
  | nil => intro F0 σ _ h0 _; simp [fs, one, h0]
  | cons g M ih =>
    intro F0 σ hd h0 hσ
    have hgM : g ∉ M := (List.nodup_cons.1 hM).1
    have ih' := ih (List.nodup_cons.1 hM).2
    have hg0 : g ∉ F0 := hd g (by simp)
    have hd' : ∀ g ∈ M, g ∉ F0 := fun x hx => hd x (by simp [hx])
    have hgT : g ∉ M.toFinset := by simpa using hgM
    rw [List.toFinset_cons, Finset.sum_powerset_insert hgT, List.map_cons, fs, ih' F0 σ hd' h0 hσ]
    congr 1
    have hun : ∀ F, F0 ∪ insert g F = insert g F0 ∪ F := by intro F; ext x; simp
    have hl : (σ.l (edg G w g).a = σ.l (edg G w g).b) ↔ Conn G F0 (G.src g) (G.dst g) := hσ _ _
    by_cases hc : Conn G F0 (G.src g) (G.dst g)
    · rw [if_pos (hl.2 hc)]
      symm
      apply Finset.sum_eq_zero
      intro F _
      rw [if_neg]
      intro hf
      rw [hun] at hf
      exact ((isForest_insert_iff G hg0).1 (isForest_mono G Finset.subset_union_left hf)).2 hc
    · rw [if_neg (fun h => hc (hl.1 h))]
      have h1 : IsForest G (insert g F0) := (isForest_insert_iff G hg0).2 ⟨h0, hc⟩
      rw [ih' (insert g F0) (mg (edg G w g).a (edg G w g).b σ) ?_ h1 ?_, Finset.mul_sum]
      · apply Finset.sum_congr rfl
        intro F hF
        have hgF : g ∉ F := fun h => hgT (Finset.mem_powerset.1 hF h)
        rw [hun, Finset.prod_insert hgF, mul_ite, mul_zero]; rfl
      · intro x hx
        rw [Finset.mem_insert, not_or]
        exact ⟨fun h => hgM (h ▸ hx), hd' x hx⟩
      · intro x y
        rw [mg_l_iff, conn_insert]
        simp only [hσ, InsertionConn, edg]

theorem total_mass_list [Fintype E] (M : List E) (hM : M.Nodup) (hu : M.toFinset = univ) :
    mass G w (fun _ => True) = fs one (M.map (edg G w)) st0 := by
  rw [mass_list G w M hM ∅ st0 (by simp) (isForest_empty G), hu, ← massOn_univ]
  · simp [massOn]
  · intro x y
    constructor
    · intro h; rw [show x = y from h]; exact conn_refl G _ _
    · intro h
      show x = y
      induction h with
      | rel a b h => obtain ⟨e, he, _⟩ := h; simp at he
      | refl a => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ h1 h2 => exact h1.trans h2

end
end Dense
