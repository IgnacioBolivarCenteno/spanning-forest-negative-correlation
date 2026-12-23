import CoverFour.MainStatements

/-!
# Statements of the steps

Each step is a proposition `..._st`; its proof is a theorem `..._pf`, possibly with other `..._st` as hypotheses. `MainFromSteps.lean`
derives the theorems from all of them. The numbers of lemmas and formulas refer to the paper (`note.tex`).

In these files the partition sums of `{c, d, g}` are numbered from 0 to 4: all separate, `cd|g`, `cg|d`, `dg|c`, `cdg`. In the paper they
are called `E, A, B, C, F`. So number 1 is `A(m)`, `Zf` is `Z(m)` and `Rf` is `R(m)`.
-/

open ForestCorrelations Finset
open scoped Classical

namespace CoverFour
universe u v

/-- The inequality with masses, formula (2.1), for partition sums `p₀` (masses 0) and `p` (masses `m`): `Z(0) A(m)² ≤ A(0) R(m)`. -/
def Fd (p₀ p : Fin 5 → ℝ) : Prop := Zf p₀ * p 1 ^ 2 ≤ p₀ 1 * Rf p

/-! ## The two identities (formula (6.1)), for any number of outside vertices and without a condition on signs -/

/-- (I1) `R(m) = K(m, m)`. -/
def ident1_st : Prop := ∀ (N : ℕ) (x : Fin N → Fin 4 → ℝ) (y : Fin 3 → ℝ) (m : Fin N → ℝ),
  Rf (PS x y m) = Ker x y m m
/-- (I2) `Z(0) A(m) = K(0, m)`. -/
def ident2_st : Prop := ∀ (N : ℕ) (x : Fin N → Fin 4 → ℝ) (y : Fin 3 → ℝ) (m : Fin N → ℝ),
  Zf (PS x y 0) * PS x y m 1 = Ker x y 0 m

/-! ## Positivity -/

/-- `Φ_k` of Remark 7.5, `(k, i, j)` cyclic. -/
def triA (b c y : Fin 3 → ℝ) (k i j : Fin 3) : ℝ :=
  b k * c k * ((b i * y j - b j * y i) - (c i * y j - c j * y i)) ^ 2
  + (b i * c j + b j * c i) * (b k - c k) ^ 2 * y k ^ 2
  + b k * c j * (c k * y i - b i * y k) ^ 2 + b i * c k * (b k * y j - c j * y k) ^ 2
  + b j * c k * (b k * y i - c i * y k) ^ 2 + b k * c i * (c k * y j - b j * y k) ^ 2
/-- The component `k` of the cross product `y × b`, `(k, i, j)` cyclic. -/
def crs (y b : Fin 3 → ℝ) (i j : Fin 3) : ℝ := y i * b j - y j * b i
/-- `Ω` of Remark 7.5. -/
def triW (b c y : Fin 3 → ℝ) : ℝ :=
  let J : Fin 3 → ℝ := ![crs y b 1 2, crs y b 2 0, crs y b 0 1]
  let K : Fin 3 → ℝ := ![crs y c 1 2, crs y c 2 0, crs y c 0 1]
  let η := y 0 + y 1 + y 2
  let v : Fin 3 → ℝ := fun k => b k - c k
  let t (e : ℝ) (i j k : Fin 3) : ℝ := b i * c j * (η ^ 2 * v k ^ 2 - 2 * e * η * v k * (J i + K j))
  (∑ k, c k) * (∑ k, b k * J k ^ 2) + (∑ k, b k) * (∑ k, c k * K k ^ 2)
    + t 1 0 1 2 + t 1 1 2 0 + t 1 2 0 1 + t (-1) 1 0 2 + t (-1) 2 1 0 + t (-1) 0 2 1
/-- The polynomial `D` with `(x₁, x₂, x₃) = (0, 1, 1)`, in the form of Remark 7.5. -/
def D0 (a b c y : Fin 3 → ℝ) : ℝ :=
  (a 0 + a 1 + a 2) * (triA b c y 0 1 2 * a 1 * a 2 + triA b c y 1 2 0 * a 0 * a 2 + triA b c y 2 0 1 * a 0 * a 1)
    - a 0 * a 1 * a 2 * triW b c y

/-- `D ≥ 0` in this case: the certificate with 1,078 blocks (Proposition 7.4 and the proof of Theorem 7.1). -/
def tri_st : Prop := ∀ a b c y : Fin 3 → ℝ, (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ b i) → (∀ i, 0 ≤ c i) → (∀ i, 0 ≤ y i) →
  0 ≤ D0 a b c y

/-- The part of `K` with three special vertices is nonnegative (compare Theorem 7.1). -/
def E3_nonneg_st : Prop := ∀ (x : Fin 3 → Fin 4 → ℝ) (y : Fin 3 → ℝ), (∀ u i, 0 ≤ x u i) → (∀ i, 0 ≤ y i) → 0 ≤ E3 x y

/-- `K` is positive semidefinite (on two mass vectors), and `Z(0) > 0`. -/
def psd_st : Prop := E3_nonneg_st → ∀ (N : ℕ) (x : Fin N → Fin 4 → ℝ) (y : Fin 3 → ℝ), (∀ u i, 0 ≤ x u i) →
  (∀ i, 0 ≤ y i) → 0 < Zf (PS x y 0) ∧ ∀ (m m' : Fin N → ℝ) (s t : ℝ),
    0 ≤ s ^ 2 * Ker x y m m + 2 * s * t * Ker x y m m' + t ^ 2 * Ker x y m' m'

/-! ## From the small model to graphs -/

/-- Edges inside the cover, then the edges from `z₁, z₂, z₃` to the ghost (the masses `ν` of these three). -/
def inner (es : List (Fin 4 × Fin 4 × ℝ)) (ν : Fin 3 → ℝ) : List (Fin 5 × Fin 5 × ℝ) :=
  es.map (fun e => (e.1.castSucc, e.2.1.castSucc, e.2.2)) ++ [(1, 4, ν 0), (2, 4, ν 1), (3, 4, ν 2)]
/-- The partition sums with these edges. -/
def PE {N : ℕ} (es : List (Fin 4 × Fin 4 × ℝ)) (x : Fin N → Fin 4 → ℝ) (y : Fin 3 → ℝ) (ν : Fin 3 → ℝ) (m : Fin N → ℝ)
    (k : Fin 5) : ℝ := valE (inner es ν) (rest x ∅ m) (cl y k)

/-- The inequality with masses for the small model without edges inside the cover. -/
def StarMassIneq : Prop := ∀ (N : ℕ) (x : Fin N → Fin 4 → ℝ) (y : Fin 3 → ℝ) (m : Fin N → ℝ), (∀ u i, 0 ≤ x u i) →
  (∀ i, 0 ≤ y i) → Fd (PS x y 0) (PS x y m)
/-- The inequality with masses for the small model with edges inside the cover and masses on `z₁, z₂, z₃`. -/
def InnerMassIneq : Prop := ∀ (es : List (Fin 4 × Fin 4 × ℝ)) (N : ℕ) (x : Fin N → Fin 4 → ℝ) (y ν : Fin 3 → ℝ)
  (m : Fin N → ℝ), (∀ e ∈ es, 0 ≤ e.2.2) → (∀ u i, 0 ≤ x u i) → (∀ i, 0 ≤ y i) → Fd (PE es x y 0 0) (PE es x y ν m)

/-- An edge `ij` of weight `q` is the limit of an outside vertex with weights `M` at `i` and `q` at `j`, divided by `M`. -/
def limit_st : Prop := StarMassIneq → InnerMassIneq

section Graph
variable {V : Type u} {E : Type v}

/-- The graph with the ghost `none`; the label `inr v` is the edge from `v` to the ghost. -/
def ghost (G : Network V E) : Network (Option V) (E ⊕ V) where
  src := Sum.elim (fun e => some (G.src e)) some
  dst := Sum.elim (fun e => some (G.dst e)) (fun _ => none)
  loopless := by rintro (e | v) <;> simp [G.loopless]

/-- The partition of `{c, d, g}` induced by `F`, numbered as in `kind`. -/
def evt (G : Network V E) (c d : V) (k : Fin 5) (F : Finset (E ⊕ V)) : Prop :=
  let cd := Conn (ghost G) F (some c) (some d)
  let cg := Conn (ghost G) F (some c) none
  let dg := Conn (ghost G) F (some d) none
  match k with
  | 0 => ¬ cd ∧ ¬ cg ∧ ¬ dg
  | 1 => cd ∧ ¬ cg
  | 2 => cg ∧ ¬ cd
  | 3 => dg ∧ ¬ cd
  | 4 => cd ∧ cg

/-- The five partition sums of `{c, d, g}` in `G` with masses `m`. -/
noncomputable def PG [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ) (c d : V) (m : V → ℝ) (k : Fin 5) : ℝ :=
  mass (ghost G) (Sum.elim w m) (evt G c d k)

/-- The inequality with masses, formula (2.1), for a graph and the pair `c, d`. -/
def MassIneq [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ) (c d : V) : Prop :=
  ∀ m : V → ℝ, m c = 0 → m d = 0 → Fd (PG G w c d 0) (PG G w c d m)

/-- `G` with a new vertex `none` joined to `d` by the new edge `none`. -/
def pend (G : Network V E) (d : V) : Network (Option V) (Option E) where
  src := fun e => e.elim (some d) (fun e => some (G.src e))
  dst := fun e => e.elim none (fun e => some (G.dst e))
  loopless := by rintro (_ | e) <;> simp [G.loopless]
end Graph

/-- A graph with cover `t`, `c = t 0`, `d` outside the cover, no edge `cd`: its partition sums are those of the small model. -/
def model_st : Prop := ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ),
  (∀ g, 0 ≤ w g) → ∀ t : Fin 4 → V, Function.Injective t → ∀ d, (∀ i, t i ≠ d) →
  (∀ g, 0 < w g → (∃ i, t i = G.src g) ∨ ∃ i, t i = G.dst g) →
  (∀ g, Link G g (t 0) d → w g = 0) →
  ∃ (es : List (Fin 4 × Fin 4 × ℝ)) (N : ℕ) (x : Fin N → Fin 4 → ℝ) (y : Fin 3 → ℝ),
    (∀ e ∈ es, 0 ≤ e.2.2) ∧ (∀ u i, 0 ≤ x u i) ∧ (∀ i, 0 ≤ y i) ∧
    PG G w (t 0) d 0 = PE es x y 0 0 ∧
    ∀ m : V → ℝ, m (t 0) = 0 → m d = 0 → ∃ (ν : Fin 3 → ℝ) (μ : Fin N → ℝ), PG G w (t 0) d m = PE es x y ν μ

/-- Lemma 2.3, the pendant vertex, with a new edge of weight 1. -/
def pendant_st : Prop := ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ),
  (∀ g, 0 ≤ w g) → ∀ c d, c ≠ d → MassIneq (pend G d) (fun e => e.elim 1 w) (some c) none → MassIneq G w c d

/-- The inequality with masses is symmetric in the two vertices. -/
def symm_st : Prop := ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ) (c d : V),
  MassIneq G w c d → MassIneq G w d c

/-- The weights with the two edges removed. -/
noncomputable def del (w : E → ℝ) (e f : E) : E → ℝ := Function.update (Function.update w e 0) f 0

/-- Proposition 2.2: the inequality with masses for the ends of `e` in `G - e - f` gives negative correlation. -/
def nc_of_mass_ineq_st : Prop := ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ),
  (∀ g, 0 ≤ w g) → ∀ e f : E, [G.src e, G.dst e, G.src f, G.dst f].Nodup →
  MassIneq G (del w e f) (G.src e) (G.dst e) → NC G w e f

/-- The weights with the other edges parallel to `e` removed. -/
noncomputable def thin {V : Type u} {E : Type v} (G : Network V E) (w : E → ℝ) (e : E) : E → ℝ :=
  fun g => if g ≠ e ∧ Link G g (G.src e) (G.dst e) then 0 else w g

/-- Edges parallel to `e` may be left out. -/
def parallel_st : Prop := ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ),
  (∀ g, 0 ≤ w g) → ∀ e f : E, [G.src e, G.dst e, G.src f, G.dst f].Nodup → NC G (thin G w e) e f → NC G w e f

end CoverFour
