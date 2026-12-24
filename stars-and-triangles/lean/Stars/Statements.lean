import Stars.Definitions
import Stars.MainStatements

/-!
# Statements of the steps

Each step is a proposition `..._st`; its proof is a theorem `..._pf` in the file that the comment names.
`MainFromSteps.lean` derives the theorem from all of them.
-/

open KGW ForestCorrelations Finset
open scoped Classical

namespace Stars
open Three
universe u v

/-! ## Graphs -/

/-- (`Graphs/Components.lean`) Combinatorics: a component in which any two edges have a common end has at most three vertices, or one of its
vertices lies on all its edges. -/
def shape_st : Prop := ∀ {V : Type u} {E : Type v} [Fintype V] (G : Network V E) (w : E → ℝ) (S : Finset V) (x : V),
  x ∉ S → (∀ g g', Inside G w S x g → Inside G w S x g' → Meet G g g') →
  (component G w S x).ncard ≤ 3 ∨ ∃ c ∈ component G w S x, ∀ g, Inside G w S x g → G.src g = c ∨ G.dst g = c

/-- (`Graphs/StarTable.lean`) The table of a piece whose inner vertices `I` form a star with centre `c` (parallel edges are added up). -/
def star_table_st : Prop := ∀ {V : Type u} {E : Type v} [Fintype V] (G : Network V E) (w : E → ℝ)
  (t : Fin 4 → V), Function.Injective t → (∀ g, 0 ≤ w g) → ∀ (L : Finset E) (I : Finset V) (c : V), c ∈ I →
  Disjoint I (univ.image t) →
  (∀ e ∈ L, (G.src e ∈ I ∨ G.dst e ∈ I) ∧ G.src e ∈ I ∪ univ.image t ∧ G.dst e ∈ I ∪ univ.image t) →
  (∀ e ∈ L, G.src e ∈ I → G.dst e ∈ I → G.src e = c ∨ G.dst e = c) →
  ∃ (l : List ((Fin 4 → ℝ) × ℝ)) (q : Fin 4 → ℝ), (∀ x ∈ l, (∀ i, 0 ≤ x.1 i) ∧ 0 ≤ x.2) ∧ (∀ i, 0 ≤ q i) ∧
    tabOn G w L t = starT l q

/-- (`Graphs/IsolatedTerminal.lean`) A graph in which one terminal has no edge: certificate with one point, `R = cr T / T 14` and `L = 0`. -/
def isolated_st : Prop := ∀ {V : Type u} {E : Type v} [Fintype V] (G : Network V E) (w : E → ℝ)
  (t : Fin 4 → V), Function.Injective t → (∀ g, 0 ≤ w g) → ∀ (L : Finset E) (i : Fin 4),
  (∀ e ∈ L, G.src e ≠ t i ∧ G.dst e ≠ t i) → Cert (tabOn G w L t)

/-- (`Graphs/NegativeCorrelation.lean`) Negative correlation is the inequality `0 ≤ QE 0 T` for the table of the graph without `e` and `f`. -/
def nc_st : Prop := ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ),
  (∀ g, 0 ≤ w g) → ∀ e f : E, [G.src e, G.dst e, G.src f, G.dst f].Nodup →
  0 ≤ QE 0 (tabOn G w ((univ.erase e).erase f) ![G.src e, G.dst e, G.src f, G.dst f]) →
  prob G w (fun F => e ∈ F ∧ f ∈ F) ≤ prob G w (fun F => e ∈ F) * prob G w (fun F => f ∈ F)

/-! ## Certificates -/

/-- (`Certificates/Nonnegative.lean`) `sd` is nonnegative at positive semidefinite matrices. -/
def sd_nonneg_st : Prop := ∀ (w : Fin 4 → ℝ) (L : Matrix (Fin 4) (Fin 4) ℝ), L.PosSemidef → 0 ≤ sd w L

/-- (`Certificates/Gluing.lean`) Gluing: `R` and `L` are added, on the product of the two probability spaces. -/
def glue_st : Prop := ∀ T S : Tab, Cert T → Cert S → Cert (tmul T S)

/-- (`Certificates/StarBound.lean`) The pointwise bound for stars: a matrix `L` of rank at most one. -/
def lower_st : Prop := ∀ Om : Matrix (Fin 4) (Fin 4) ℝ, Om.PosSemidef →
  ∃ L : Matrix (Fin 4) (Fin 4) ℝ, L.PosSemidef ∧ L 0 3 - L 1 2 = Om 0 2 * Om 1 3 - Om 0 3 * Om 1 2 ∧
    ∀ N : Fin 4 → ℝ, sd (N + ![Om 0 2, Om 0 3, Om 1 2, Om 1 3]) L ≤ Psi0 N 1 Om

/-! ## The star formula -/

/-- (`StarFormula/OneVertex.lean`) One inner vertex is a mean of bundles, for every table. -/
def vertex_st : Prop := ∀ (E p : Fin 4 → ℝ) (T : Tab), (∀ i, 0 ≤ p i) →
  QE E (tmul (Lam p) T) = (1 + tot p) ^ 2 * mean p fun n => QE (fun i => E i + 1 / (1 + tot p) * cross n i) T

/-- (`StarFormula/DegreeTwo.lean`) For fixed marks `Psi` is a polynomial of degree at most 2 in the probability `u` of a leaf. -/
def quad_st : Prop := ∀ (s : St ℝ) (p n : Fin 4 → ℝ) (u : ℝ), (∀ i, 0 ≤ p i) →
  Psi (s.shift p u n) = (1 - u) * Psi (s.shift p 0 n) + u * Psi (s.shift p 1 n)
    - u * (1 - u) * ((Psi (s.shift p 2 n) - 2 * Psi (s.shift p 1 n) + Psi (s.shift p 0 n)) / 2)

/-- (`StarFormula/MarksAtTheHub.lean`) Marks at the hub with means `p` and `q` add up to marks with mean `q + p` (degree at most 2 in each mark). -/
def hub_add_st : Prop := ∀ (s : St ℝ) (p q : Fin 4 → ℝ), (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ q i) →
  (mean q fun n => mean p fun m => Psi { s with h := fun i => s.h i + n i + m i }) =
    mean (q + p) fun n => Psi { s with h := fun i => s.h i + n i }

/-- The coefficient of the product of all `u_i²` on both sides, for the leaves `ps`. -/
def BaseAt (ps : List (Fin 4 → ℝ)) : Prop := ∀ E q : Fin 4 → ℝ, (∀ i, 0 ≤ q i) →
  QE E (tabOp (ps.map Op.top) q) = rhs (ps.map Op.top) E q

/-- (`BaseCases/NoLeaf.lean`) No leaf: 111 terms in 8 variables. -/
def base0_st : Prop := BaseAt []

/-- (`BaseCases/OneLeaf.lean`) One leaf: 3,604 terms in 12 variables. -/
def base1_st : Prop := ∀ p : Fin 4 → ℝ, (∀ i, 0 ≤ p i) → BaseAt [p]

/-- (`BaseCases/TwoLeaves.lean`) Two leaves: 34,103 terms in 16 variables, degree 2 in `(E, q)`. -/
def base2_st : Prop := ∀ p₁ p₂ : Fin 4 → ℝ, (∀ i, 0 ≤ p₁ i) → (∀ i, 0 ≤ p₂ i) → BaseAt [p₁, p₂]

/-- (`BaseCases/ThreeLeaves.lean`) Three leaves: 28,639 terms in 12 variables, free of `E` and `q`. -/
def base3_st : Prop := ∀ p₁ p₂ p₃ : Fin 4 → ℝ, (∀ i, 0 ≤ p₁ i) → (∀ i, 0 ≤ p₂ i) → (∀ i, 0 ≤ p₃ i) →
  BaseAt [p₁, p₂, p₃]

/-- (`BaseCases/FourLeaves.lean`) Four or more leaves: both sides are 0, because of their degree. -/
def base4_st : Prop := ∀ ps : List (Fin 4 → ℝ), 4 ≤ ps.length → (∀ p ∈ ps, ∀ i, 0 ≤ p i) → BaseAt ps

/-- The star formula for any number of leaves. -/
def formula_st : Prop := ∀ (l : List ((Fin 4 → ℝ) × ℝ)), (∀ x ∈ l, ∀ i, 0 ≤ x.1 i) → ∀ E q : Fin 4 → ℝ, (∀ i, 0 ≤ q i) →
  QE E (tabOp (l.map fun x => Op.leaf x.1 x.2) q) = rhs (l.map fun x => Op.leaf x.1 x.2) E q

/-- (`StarFormula/Induction.lean`) The induction: both sides have degree at most 2 in each `u`, and they agree at `u = 0` and at `u = 1`. -/
def induction_st : Prop := vertex_st → quad_st → hub_add_st → (∀ ps : List (Fin 4 → ℝ), (∀ p ∈ ps, ∀ i, 0 ≤ p i) → BaseAt ps) →
  formula_st

/-! ## Certificates of stars and of pieces with at most three inner vertices -/

/-- (`StarCertificate/Result.lean`) The tables of stars have certificates. -/
def star_cert_st : Prop := formula_st → lower_st → ∀ (l : List ((Fin 4 → ℝ) × ℝ)) (q : Fin 4 → ℝ),
  (∀ x ∈ l, (∀ i, 0 ≤ x.1 i) ∧ 0 ≤ x.2) → (∀ i, 0 ≤ q i) → Cert (starT l q)

/-- (`Triangle/Definitions.lean`) Three inner vertices with any edges between them (the triangle). -/
def three_cert_st : Prop := formula_st → ∀ (s : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ), NnG s r → Cert (PT s r)

end Stars
