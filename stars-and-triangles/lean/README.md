# Lean proof of the theorem on stars and triangles

`Stars.star_theorem` is Theorem 1.1 of [the paper](../note.pdf) (the theorem of [the README](../README.md) of the folder above). It is
proved without further hypotheses, and nothing is quoted from the literature.

```lean
theorem star_theorem : StarTheorem.{u, v}

/-- **The star theorem.** Let `e` and `f` have four different ends. If no component of `G` without the four ends that is
adjacent to all four of them contains two disjoint edges, then `e` and `f` are negatively correlated. -/
def StarTheorem : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ), (∀ g, 0 ≤ w g) →
    ∀ e f : E, [G.src e, G.dst e, G.src f, G.dst f].Nodup →
    (∀ x ∉ ends G e f, (∀ a ∈ ends G e f, AdjacentTo G w (ends G e f) x a) →
      ∀ g g', Inside G w (ends G e f) x g → Inside G w (ends G e f) x g' → Meet G g g') →
    prob G w (fun F => e ∈ F ∧ f ∈ F) ≤ prob G w (fun F => e ∈ F) * prob G w (fun F => f ∈ F)
```

The definitions it uses, from `Stars/MainStatements.lean`:

```lean
/-- The edge `g` has positive weight and both ends in the component of `x` in `G - S`. -/
def Inside (G : Network V E) (w : E → ℝ) (S : Finset V) (x : V) (g : E) : Prop :=
  0 < w g ∧ G.src g ∈ component G w S x ∧ G.dst g ∈ component G w S x

/-- The edges `g` and `g'` have a common end. -/
def Meet (G : Network V E) (g g' : E) : Prop :=
  G.src g = G.src g' ∨ G.src g = G.dst g' ∨ G.dst g = G.src g' ∨ G.dst g = G.dst g'
```

from `ThreeVertices/MainStatements.lean`:

```lean
/-- The four ends of `e` and `f`. -/
noncomputable def ends (G : Network V E) (e f : E) : Finset V := {G.src e, G.dst e, G.src f, G.dst f}

def component (G : Network V E) (w : E → ℝ) (S : Finset V) (x : V) : Set V := {y | Reach G w S x y}

def AdjacentTo (G : Network V E) (w : E → ℝ) (S : Finset V) (x a : V) : Prop :=
  ∃ y ∈ component G w S x, ∃ g, 0 < w g ∧ Link G g y a
```

and from `ForestCorrelations/Model.lean`:

```lean
structure Network (V : Type u) (E : Type v) where
  src : E → V
  dst : E → V
  loopless : ∀ e, src e ≠ dst e

def Link (e : E) (x y : V) : Prop :=
  (G.src e = x ∧ G.dst e = y) ∨ (G.src e = y ∧ G.dst e = x)

def Conn (F : Finset E) : V → V → Prop :=
  Relation.EqvGen (fun x y => ∃ e ∈ F, Link G e x y)

def IsForest (F : Finset E) : Prop :=
  ∀ e ∈ F, ¬ Conn G (F.erase e) (G.src e) (G.dst e)

def Reach (S : Finset V) (x y : V) : Prop :=
  x ∉ S ∧ y ∉ S ∧
    Relation.EqvGen (fun i j => i ∉ S ∧ j ∉ S ∧ ∃ e, 0 < w e ∧ Link G e i j) x y

def mass (P : Finset E → Prop) : ℝ :=
  ∑ F ∈ (Finset.univ : Finset E).powerset.filter (fun F => IsForest G F ∧ P F),
    ∏ e ∈ F, w e

def prob (P : Finset E → Prop) : ℝ := mass G w P / mass G w (fun _ => True)
```

So `G` is a finite multigraph without loops, `prob` is the probability under the random spanning forest with edge weights `w`, and the
four ends of `e` and `f` are distinct. Parallel edges are allowed; two parallel edges have a common end, so they are not disjoint. Edges of
weight 0 are allowed and count as absent in `Reach`, `Inside` and `AdjacentTo`. Loops are excluded; a loop lies in no forest, so deleting
the loops changes nothing.

To check the statement, read `Stars.lean`, where it is written out a second time with `ends`, `component`, `AdjacentTo`, `Inside` and `Meet`
unfolded, and the definitions above from `ForestCorrelations/Model.lean`. Everything else is checked by Lean.

`Stars.components_at_most_three` is Theorem 1.2 of our
[paper on components with at most three vertices](https://doi.org/10.5281/zenodo.25544843), derived from `star_theorem`: two disjoint edges have
four different ends, so a component with at most three vertices does not contain them.

## Build

The folder contains all files that are needed except Mathlib. With [elan](https://github.com/leanprover/elan) installed, in this folder:

```bash
lake exe cache get
```

```bash
LEAN_NUM_THREADS=1 lake build
```

The first command downloads the compiled Mathlib library. The second compiles 133 files. With Lean called directly,
two files at a time, on a laptop with 16 GB of memory they took 20 minutes (36 minutes of compile time in all). A single file needs up to
3.8 GB of memory (the files `TwoLeavesPart09` to `Part12`), and the compiled files take 2.6 GB. The last module, `Stars.lean`, prints the
statement and the axioms, which are `propext`, `Classical.choice` and `Quot.sound`. `native_decide` is not used.

`lake build` was run in a copy of this folder, offline, with Mathlib v4.36.0 already installed: first for 110 of the files with
`LEAN_NUM_THREADS=2`, then with the command above for the whole package. It compiled all 133 files in 27 minutes with at most 4.5 GB of memory
in use, and the compiled files, with those that lake adds, take 3.3 GB. `lake exe cache get` was not run in this folder.

## The route of the proof

The plan is that of the paper: tables of 15 numbers, a gap with real bundles `E` at the four crossing pairs, a property of tables that
survives gluing, and a mean of squares for stars and triangles. The property is a different one, so Lean confirms the theorem, not every step
of the paper. The two matrices of Section 3 of the paper, the estimate of the second matrix in Section 5 (Proposition 5.3),
the closure computation for stars (Proposition 6.1) and the six determinants for the triangle (Proposition 7.1) do not occur.

**1. Tables** (`ThreeVertices/Defs`, `ThreeVertices/Graphs/`). The table `T` of a graph with four terminals 0, 1, 2, 3 (the ends of
`e = 01` and `f = 23`) gives, for each of the 15 partitions of the terminals, the total weight of the forests that induce it. If two graphs
share only terminals, the table of the union is the product `tmul` of the tables.

**2. The gap** (`Stars/Definitions`, `Graphs/NegativeCorrelation`). `QE E T` is the polynomial `gap_E(T)` of Section 2 of the paper, for a real
number `E i` at each of the crossing pairs 02, 03, 12, 13. If `0 ≤ QE 0 T` for the table of the graph without `e` and `f`, then `e` and
`f` are negatively correlated.

**3. Certificates** (`Certificates/`). For a symmetric 4 x 4 matrix `V` let `sdet V = V00 V33 + V11 V22 - 2 (V01 V23 + V02 V13 - V03 V12)`, so that
`sdet (v vᵀ) = det(v)²` for `v` read as a 2 x 2 matrix; `sdet` is nonnegative at positive semidefinite matrices. A table `T` has a
certificate (`Cert T`) if `T 14 > 0` and there are finitely many atoms `i` with weights `q_i ≥ 0` of sum 1, vectors `R_i` and positive
semidefinite matrices `L_i` such that the means of `R_i`, of `det R_i` and of `(L_i)03 - (L_i)12` have the values given by `T`, and

```text
(T 14)² Σ q_i sdet((E + R_i)(E + R_i)ᵀ + L_i) ≤ QE E T   for all E.
```

At `E = 0` this gives `0 ≤ QE 0 T`. If `T` and `S` have certificates, then so has `tmul T S`, with the atoms `(i, j)`, `R_i + R_j` and
`L_i + L_j` (`Gluing`).

**4. A missing terminal** (`Graphs/IsolatedTerminal`). If one terminal has no edge, one atom with `L = 0` is enough. This uses the inequality
`Q² ≤ P12 P13 P23` for three vertices of a random forest, which is proved in `ThreeVertices/Correlation/IsolatedTerminal` from the
stability theorem of the library `ForestCorrelations`.

**5. The star formula** (`StarFormula/`, `BaseCases/`). For a star with any number of leaves, with spokes at the hub and at the leaves,
`QE E T` is the mean of an explicit polynomial `Psi` over independent marks at the inner vertices, one for each terminal; a mark with mean
`p` takes the values 0 and `1 + p`. This is Proposition 6.1 of the paper, with spokes at the hub. Proof by induction on the leaves: both sides
have degree at most 2 in the probability `u` with which a leaf joins the hub. At `u = 0` the leaf is a single inner vertex (`OneVertex`), at
`u = 1` its marks are added to those of the hub (`MarksAtTheHub`). What remains is the coefficient of `u²` for every leaf (`Op.top`). It is
a polynomial identity for 0, 1, 2 and 3 leaves (`NoLeaf`, `OneLeaf`, `TwoLeaves`, `ThreeLeaves`), and for four or more leaves both sides are 0,
because of their degree (`FourLeaves`). The identity for two leaves has about 34,000 terms and is split into 45 coefficients.

**6. The certificate of a star** (`Certificates/StarBound`, `StarCertificate/`). The atoms are the values of the marks. For fixed marks `Psi` is at
least `sdet` at a shift of `E`, with a matrix `L` of rank at most one. The three means follow from the star formula, by differences in
`E`, and from the independence of the marks.

**7. The triangle** (`Triangle/`). The formula for the triangle is derived from the star formula with two leaves: both sides are combinations of
14 functions of the three edge weights, and two such functions are equal if they agree whenever one of the weights is 0. The pointwise bound is
Cauchy's inequality after one identity with about 11,000 terms (`ShiftIdentity`).

**8. Graphs** (`Graphs/Components`, `Graphs/StarTable`, `Triangle/Table`, `MainFromSteps`). A component in which any two edges meet has at most three
vertices, or a vertex that lies on all its edges. In the first case its table is that of a triangle (with weights that may be 0), in the
second that of a star; parallel edges are added up. The graph without `e` and `f` is the union of the edges between terminals and of one
piece for each component, so its table is a product of tables with certificates.

## Contents

- `Stars.lean`: the theorem, its statement written out, the axioms. `Stars/MainStatements.lean`: the definitions of the statement.
- `Stars/Statements.lean`: the statements of the steps, as propositions `..._st`; their proofs are theorems `..._pf`. Those for the triangle are in
  `Triangle/Definitions.lean`. `Stars/MainFromSteps.lean` derives the theorem from them.
- `Stars/Definitions.lean`: the gap `QE`, `sdet`, the tables of stars, the two sides of the star formula, `Cert`.
- `Stars/Graphs/`, `Certificates/`, `StarFormula/`, `BaseCases/`, `StarCertificate/`, `Triangle/`: the steps, as described above.
- `ThreeVertices/` (17 files) and `Criterion/` (24 files): tables of graphs, their product, small graphs, the case of a missing terminal, and
  the passage from the table to the probabilities. They are the needed files of the
  [Lean proof for components with at most three vertices](https://doi.org/10.5281/zenodo.25544843); only an import line and two comments
  in `ThreeVertices/Defs` and `ThreeVertices/Statements` differ. Numbers of statements in their comments refer to that paper.
- `Full/` and `USF/` (4 files): the partition of four terminals induced by a forest. They are files of the
  [Lean proof of the bound with the constant 76/75](https://doi.org/10.5281/zenodo.25341014); import lines and header comments differ. The bound itself is not used.
- `ForestCorrelations/` (39 files): a part of the Lean library of Kortchemski et al., ported to Lean v4.36.0 (see [PORT.md](PORT.md)), with its licence. It
  provides the definitions of the random forest, the decomposition of a graph into components at a set of vertices, and the stability theorem.

Long formulas and lists, as in `BaseCases/` and `StarFormula/OneVertex.lean`, were written by programs. The proof does not depend on how
they were found: Lean checks everything it uses about them.

The files in `Stars/` and `ThreeVertices/` were written by agents running Anthropic's Claude Opus 5.6, those in `Full/` and `USF/` with
Anthropic's Claude. In `Criterion/` the definitions and determinant identities (`Defs`, `Determinant`, `Minors`) were written by Claude
Opus 5.5 and `Sylvester` by Google's Gemini 4 Neon, the rest by Claude Opus 5.6.
