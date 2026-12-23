# Lean proof of the theorems on graphs with a vertex cover of size at most four

`CoverFour.main1` is Theorem 1.1, `CoverFour.main2` is Theorem 1.2, and `CoverFour.corollaryA`, `CoverFour.corollaryB` are the two
parts of Corollary 1.3 of [the paper](../note.pdf) (Theorems 1 and 2 of [the README](../README.md) of the folder above). All are proved
without further hypotheses.

```lean
theorem main1 : Theorem1.{u, v}
theorem main2 : Theorem2.{u, v}
theorem corollaryA : CorollaryA.{u, v}
theorem corollaryB : CorollaryB.{u, v}

/-- Theorem 1.1: a vertex cover of size at most 4 gives negative correlation for every two distinct edges. -/
def Theorem1 : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ), (∀ g, 0 ≤ w g) →
    ∀ T : Finset V, T.card ≤ 4 → Covers G w T → ∀ e f : E, e ≠ f → NC G w e f

/-- Theorem 1.2: if `G - e - f` has a vertex cover of size at most 4 that contains an end of `e`, then `e` and `f` are
negatively correlated in the random forest of `G`. -/
def Theorem2 : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ), (∀ g, 0 ≤ w g) →
    ∀ e f : E, e ≠ f →
      (∃ T : Finset V, T.card ≤ 4 ∧ Covers (without G {e, f}) (fun g => w g) T ∧ (G.src e ∈ T ∨ G.dst e ∈ T)) →
      NC G w e f

/-- Corollary 1.3 (a): if `G - f` has a vertex cover of size at most 4, then `f` and every other edge `e` are negatively
correlated. -/
def CorollaryA : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ), (∀ g, 0 ≤ w g) →
    ∀ f : E, (∃ T : Finset V, T.card ≤ 4 ∧ Covers (without G {f}) (fun g => w g) T) → ∀ e : E, e ≠ f → NC G w e f

/-- Corollary 1.3 (b): if `G - e - f` has a vertex cover of size at most 3, then `e` and `f` are negatively correlated. -/
def CorollaryB : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ), (∀ g, 0 ≤ w g) →
    ∀ e f : E, e ≠ f → (∃ T : Finset V, T.card ≤ 3 ∧ Covers (without G {e, f}) (fun g => w g) T) → NC G w e f
```

The definitions they use, from `CoverFour/MainStatements.lean`:

```lean
/-- Negative correlation of the edges `e` and `f` in the random spanning forest. -/
def NC {V : Type u} {E : Type v} [Fintype E] (G : Network V E) (w : E → ℝ) (e f : E) : Prop :=
  prob G w (fun F => e ∈ F ∧ f ∈ F) ≤ prob G w (fun F => e ∈ F) * prob G w (fun F => f ∈ F)

/-- `T` meets every edge of positive weight. -/
def Covers {V : Type u} {E : Type v} (G : Network V E) (w : E → ℝ) (T : Finset V) : Prop :=
  ∀ g, 0 < w g → G.src g ∈ T ∨ G.dst g ∈ T

/-- The graph without the edges in `S`; the vertices stay. -/
def without {V : Type u} {E : Type v} (G : Network V E) (S : Set E) : Network V {g : E // g ∉ S} where
  src g := G.src g
  dst g := G.dst g
  loopless g := G.loopless g
```

and from `ForestCorrelations/Model.lean` in [the folder of the 76/75 bound](../../forest-edge-bound-76-75/lean):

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

def mass (P : Finset E → Prop) : ℝ :=
  ∑ F ∈ (Finset.univ : Finset E).powerset.filter (fun F => IsForest G F ∧ P F),
    ∏ e ∈ F, w e

def prob (P : Finset E → Prop) : ℝ := mass G w P / mass G w (fun _ => True)
```

So `G` is a finite multigraph without loops and `prob` is the probability under the random spanning forest with edge weights `w`.
Three points differ from the paper. Parallel edges are allowed. Edges of weight 0 are allowed and count as absent: a cover has to meet
only the edges of positive weight, which makes the statements slightly stronger (`Theorem2AllEdges` is Theorem 1.2 with a cover that meets
the edges of weight 0 as well). Loops are excluded; a loop lies in no forest, so deleting the loops changes nothing.

To check the statements, read `CoverFour.lean`, where they are written out a second time with `Covers`, `without` and `NC` unfolded, and
`ForestCorrelations/Model.lean`; everything else is checked by Lean.

## Build

The package uses the two others of this repository, in `../../components-of-at-most-three-vertices/lean` and
`../../forest-edge-bound-76-75/lean`, so all three folders are needed, in the places they have in the repository. With
[elan](https://github.com/leanprover/elan) installed, in this folder:

```bash
lake exe cache get
```

```bash
LEAN_NUM_THREADS=1 lake build
```

The first command downloads the compiled Mathlib library. The second compiles 209 files: 92 of this folder, 29 of the package on components with
at most three vertices and 88 of the package of the 76/75 bound. On a laptop with 16 GB of memory this took about 20 minutes, half of the
files with `LEAN_NUM_THREADS=2`. One thread needed at most 3.3 GB of memory in the half for which it was used, two threads more than 4 GB. The build folders take 1.4 GB. The last module,
`CoverFour.lean`, prints the four statements and the axioms, which are `propext`, `Classical.choice` and `Quot.sound`. Many finite checks are
made by evaluation in the Lean kernel (`decide +kernel`); `native_decide` is not used.

## The route of the proof

Lean confirms the theorems, not the argument of the paper. The plan is the same: an inequality for graphs with a real mass at every vertex,
two identities for a kernel `K`, and the Cauchy-Schwarz inequality. The two identities are proved in a different way. The paper
writes `K` as a sum over pairs of paths, and reduces the first identity to a finite list of graphs and the second to a count of set
partitions. In Lean there are no paths, no list of graphs and no set partitions of paths: `K` is a sum over at most three outside vertices, and
both identities are proved by a certificate of linear algebra that treats one outside vertex at a time.

Notation: `c, z₁, z₂, z₃` is the cover, `d` the other end of `e = cd`, `m` a vector of real masses. The *ghost* `g` is an additional vertex, joined
to every vertex `v` by an edge of weight `m_v`. All other vertices are *outside vertices*. `Z(m)`, `A(m)`, `R(m)` are as in Section 2 of the paper.

**1. Reduction to the inequality with masses** (`Graphs/NegativeCorrelation`, `TwoMasses`, `SecondOrder`, `ParallelEdges`). If
`Z(0) A(m)² ≤ A(0) R(m)` holds for `G - e - f` and the ends `c, d` of `e`, for all `m`, then `e` and `f` are negatively correlated. As in Proposition 2.2
of the paper, this is the second order at `m = 0` in the masses at the two ends of `f`. Edges parallel to `e` may be left out. For two edges
with a common end the inequality is taken from the library `ForestCorrelations`; it holds in every graph.

**2. The small model** (`Model`, `Graphs/ForestRecursion`, `Labellings`, `SmallModel`). Let `d` be outside the cover. The outside vertices are
not joined to each other, so each of them acts on functions of the partition of the five terminals `c, z₁, z₂, z₃, g` by an operator that
depends only on its four weights and its mass. The forest sums of the graph are products of these operators, evaluated with the star of `d`.

**3. Three simplifications.** If `d` is in the cover, a pendant vertex at `d` takes its place (`Graphs/PendantVertex`; Lemma 2.3 of the paper).
An edge between two vertices of the cover, or a mass on one of them, is the limit of an outside vertex with a large weight, divided by this weight
(`Graphs/EdgesInTheCover`). The inequality is symmetric in `c` and `d` (`Graphs/ParallelEdges`).

**4. The kernel** (`Model`). `K(m, m')` is a sum over the sets of 0, 1, 2 or 3 *special* outside vertices and over sets of one or two edges at each
of them. For at most two special vertices a term is a product of edge weights times `ψ(m) ψ(m')`, where `ψ` is a signed forest sum. For three special
vertices it is `E3 · ℓ(m) ℓ(m')`, where `ℓ` is a product over the other outside vertices and `E3` a polynomial in 15 edge weights.

**5. The two identities** (`Automaton/`, `PathIdentities/`, `Meaning/`, `ThreeSpecial/`): `R(m) = K(m, m)` and `Z(0) A(m) = K(0, m)` for every number of outside
vertices, all real weights and all masses. The difference of the two sides is computed by an automaton that reads the outside vertices one after the
other. A state consists of the number of special vertices met so far and of a partition with marks for each of the two factors.
In the certificate every state is a combination of 256 pivot states for the first identity and of 824 for the second; the start state is the
empty combination. The kernel checks that the values for no outside vertices obey these rules, and that one more outside vertex preserves
them; this is an identity for each of 243 monomials in its weights. By induction the start state has the value 0, which is the identity. `Automaton/Soundness` proves that the
check is sufficient, `Meaning/` that the automaton computes the two sides, and `ThreeSpecial/` the part with three special vertices, which is one polynomial identity.
The header of `Automaton/Functionals.lean` describes states, tables and rules in detail.

**6. Positivity** (`Positivity/`, `Certificate/`). `E3` is at least the polynomial `D` of formula (6.5) of the paper. `D ≥ 0` is
proved as in Section 7 there: the gradient at the row sums is a sum of nine squares, so one of the three weights at `c` may be made 0, and for the
remaining polynomial there is a certificate with 12 cases and 1,078 positive definite blocks. It is the certificate of `../checks`, checked here by
the Lean kernel. So `K` is positive semidefinite.

**7. The end** (`MainFromSteps`, `CoverFour.lean`). The Cauchy-Schwarz inequality for `K` at `0` and `m` is
`(Z(0) A(m))² ≤ Z(0) A(0) R(m)`. With steps 1 to 3 this gives Theorem 1.2. Theorem 1.1 and both parts of the corollary follow from it.

## Contents

- `CoverFour.lean`: the theorems, their statements written out, the axioms. `CoverFour/MainStatements.lean`: the definitions of the statements.
- `CoverFour/Statements.lean`: the statements of the steps, as propositions `..._st`; their proofs are theorems `..._pf`.
  `MainFromSteps.lean` derives the theorems from them.
- `CoverFour/Model.lean`: the small model and the kernel. `Graphs/`: steps 1 to 3.
- `CoverFour/Automaton/`: the tables, the computation of the kernel check and its soundness. `PathIdentities/`: the two certificates and the two
  identities. `Meaning/`: what the automaton computes. `ThreeSpecial/`: the polynomial `E3` as a value of the automaton.
- `CoverFour/Certificate/`: a checker for polynomial identities and sums of squares, and the 12 cases. `Positivity/`: the rest of step 6.

From the package of the 76/75 bound the proof uses `ForestCorrelations/`, the Lean library of Kortchemski et al., ported to Lean v4.36.0 (see
[PORT.md](../../forest-edge-bound-76-75/lean/PORT.md)), which provides the definitions and the case of a common end; and from the package on components with
at most three vertices the forest sums sorted by the partition of four vertices. The main theorems of these two packages are not used.

The tables, the data of the certificates and the lists in `ThreeSpecial/SortedTerms.lean` were generated by programs. The proof does not depend on how they were
found: Lean checks everything it uses about them.

The Lean proof was written by agents running Anthropic's Claude Opus 5.6.
