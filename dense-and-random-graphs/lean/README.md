# Lean proof of Theorem 1.1 (a) and Theorem 2.1

The folder proves two of the theorems of [the paper](../note.pdf), both with the strict inequality `<` and without further hypotheses:

- **Theorem 1.1 (a)**: `Paper.theorem_1_1_a`, and for its second sentence `Paper.theorem_1_1_a_degree`;
- **Theorem 2.1**, the criterion for one pair of edges: `Paper.theorem_2_1`.

They follow from more general statements, for graphs with parallel edges, which are listed below.

**Not proved here:** the parts (b), (c), (d) of Theorem 1.1, that is, their deduction from Theorem 2.1; the asymptotic formula (Theorem 2.2); Corollary 1.3; and
Theorems 1.2, 1.4 and 2.3.

## What to read

Lean checks the proofs. What remains to be checked by a reader is that the statements say what they should. They are in `Dense/Statements.lean`, together with all
definitions that they use, and `Dense.lean` writes them out a second time. The first part of that file needs Mathlib only:

```lean
/-- A weighted graph on `V`: symmetric weights `w i j ≥ 0` with `w i i = 0`. The pair `ij` is an edge if `w i j > 0`. -/
structure WGraph (V : Type u) where
  w : V → V → ℝ
  symm : ∀ i j, w i j = w j i
  diag : ∀ i, w i i = 0
  nonneg : ∀ i j, 0 ≤ w i j

variable (G : WGraph V) [Fintype V]

/-- The simple graph of the edges. -/
def gr : SimpleGraph V where
  Adj i j := 0 < G.w i j

/-- The weight of the unordered pair `s(i, j)`. -/
def wt : Sym2 V → ℝ := Sym2.lift ⟨G.w, G.symm⟩

/-- The spanning forests: the sets of edges without a cycle. -/
noncomputable def forests : Finset (Finset (Sym2 V)) :=
  G.gr.edgeFinset.powerset.filter fun F => (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).IsAcyclic

/-- `P A` is the probability that the random forest `F` satisfies `A`; the probability of `F` is proportional to the product of its weights. -/
noncomputable def P (A : Finset (Sym2 V) → Prop) : ℝ :=
  (∑ F ∈ G.forests.filter A, ∏ e ∈ F, G.wt e) / ∑ F ∈ G.forests, ∏ e ∈ F, G.wt e
```

(The proofs of two properties inside `gr` are omitted here.) The first theorem reads:

```lean
def Theorem_1_1_a : Prop :=
  ∀ δ m M : ℝ, 0 < δ → 0 < m → ∃ n₀ : ℕ, ∀ (V : Type u) [Fintype V] (G : WGraph V), n₀ ≤ Fintype.card V →
    (∀ i j, 0 < G.w i j → m ≤ G.w i j ∧ G.w i j ≤ M) →
    (∀ x y, x ≠ y → δ * Fintype.card V ≤ ((univ.filter fun z => 0 < G.w x z ∧ 0 < G.w y z).card : ℝ)) →
    ∀ a b c d : V, 0 < G.w a b → 0 < G.w c d → s(a, b) ≠ s(c, d) →
    G.P (fun F => s(a, b) ∈ F ∧ s(c, d) ∈ F) < G.P (fun F => s(a, b) ∈ F) * G.P (fun F => s(c, d) ∈ F)
```

In words: the weights of the edges lie in `[m, M]`, and any two vertices have at least `δ n` common neighbours; then any two distinct edges `ab` and `cd` are
strictly negatively correlated, if the number `n` of vertices is at least `n₀`, which depends only on `δ`, `m` and `M`. In `Theorem_1_1_a_degree` the
condition on common neighbours is replaced by `(1/2 + δ) n` neighbours of every vertex. In `Theorem_2_1` the weights are at most `M` and `G.lam2`,
the second smallest eigenvalue of the Laplace matrix, is at least `δ n`; the edges `ab` and `cd` have a common end, or the number `n² wbar + κ` of the paper is at least `C₀`.
The numbers `n₀` and `C₀` are chosen before the graph; they are not explicit.

## The general statements

Here `G : Network V E` is a finite multigraph without loops, `w` gives weights `≥ 0`, and `prob G w` is the probability under the random spanning forest; these
definitions are in `ForestCorrelations/Model.lean`. `wt G w x y` is the total weight of the edges between `x` and `y`. In all of them `e` and `f` are distinct edges with
`w e > 0` and `w f > 0`, and the claim is `prob G w (e, f ∈ F) < prob G w (e ∈ F) * prob G w (f ∈ F)`.

| Theorem | Hypotheses |
|---|---|
| `Dense.dense_strict` | no parallel edges, weights 1, `n ≥ n₀(δ)`, every vertex has at least `(1/2 + δ) n` neighbours |
| `Dense.overlap_strict` | `wt G w x y ≤ M`, `n ≥ n₀(δ, M)`, and the sum over `z` of `min (wt G w x z) (wt G w y z)` is at least `δ n`, for all `x`, `y` |
| `Dense.criterion_strict` | `wt G w x y ≤ M`, `n ≥ n₀(δ, M)`, spectral gap of `G` at least `δ n`, and `e`, `f` have a common end or `n² wbar + κ ≥ C₀(δ, M)` |
| `Dense.gap_strict` | the same, with the bound `M` and the spectral gap asked of `H = G - e - f` in place of `G` |
| `Dense.incident_strict` | `e = ra`, `f = rb`, and `a = b` or a path of edges of positive weight joins `a` to `b` without passing through `r`; no condition on `n` |

The spectral gap is written as an inequality for all vectors `x` with sum 0; `Paper.WGraph.lam2_iff` proves that for simple graphs this is the same as `λ₂ ≥ δ n`. If `e` or `f`
has weight 0, both sides of the claim are 0. The last part of `Dense/Statements.lean` has versions with `≤` in which this is allowed: `Dense.dense_theorem`,
`Dense.overlap_theorem` and `Dense.gap_theorem`.

No statement is empty. `Dense/Examples.lean` shows that large complete graphs with any weights in `[m, M]`, `m > 0`, satisfy the hypotheses of `overlap_strict`, and that large complete
bipartite graphs `K_{m,m}` with weights 1 satisfy those of `gap_strict` for every pair of edges; `Paper.one_hyp` does this for `theorem_2_1` and
complete graphs. `MathlibForm.dense_strict` states `dense_strict` as an inequality between numbers of forests of a `SimpleGraph`.

## Build

With [elan](https://github.com/leanprover/elan) installed, in this folder:

```bash
lake exe cache get
```

```bash
LEAN_NUM_THREADS=1 lake build
```

The first command downloads the compiled Mathlib library. The second compiles 77 files, 36 of the proof and 41 of the library
`ForestCorrelations`; it takes up to 25 minutes and less than 2 GB of memory (without the setting `LEAN_NUM_THREADS=1` it is faster and
needs more memory). The last file, `Dense.lean`, prints the axioms, which are `propext`, `Classical.choice` and `Quot.sound`.
`native_decide` is not used.

## The route of the proof

Lean confirms the statements, not the argument of the paper. There is no logarithm, no expansion in polymers and no matrix tree theorem, and eigenvalues occur only
where the hypothesis `λ₂ ≥ δ n` is translated into an inequality. The final expression for the gap has the same main terms as the formula in the paper.

Notation: `H = G - e - f` with `n` vertices, `e = ab`, `f = cd`; `x`, `y` are the weights of `e` and `f`.

**1. An exact formula** (`ForestSums`, `Minor`, `Exact`, `Forest`). For every vector `p` with sum 1, the forest sum of a graph is minus a sum over the sets `S`
of vertices of a coefficient `cf(S)` times the principal minor, on the complement of `S`, of the Laplace matrix bordered by `p`. The coefficient is a signed sum over
matchings in `S`, with factorials. The proof is by deletion and contraction.

**2. Two marked edges** (`Border`, `Gap`). By Jacobi's identity the forest sum of `H + e + f` is `T (q0 + x qe + y qf + x y qef)`, where `T` is the determinant factor
and each `q` is a sum over `S` of coefficients times minors of the inverse matrix. Since `T` is not 0, strict negative correlation is `qe qf - q0 qef > 0`.

**3. Potentials** (`Potential`, `Spectral`). If any two vertices have common neighbours of total weight at least `δ n`, a comparison of the largest and the smallest value
bounds the solutions of the Laplace equation; if there is a spectral gap, the Cauchy-Schwarz inequality and one row of the equation do. Both give the entries of the inverse:
the inverse of the degree on the diagonal, up to `O(1/n²)`, and `O(1/n²)` elsewhere. The later steps use only this.

**4. The constants in the potentials** (`Setup`, `Gauge`). The vector `p` is chosen such that the potential of `f` vanishes at `a` and the potential of `e` at `c`. So the
negative terms that occur in Section 6 of the paper do not appear.

**5. Bounds for the sums over sets** (`Count`, `Coef`, `Perm`, `Perm2`, `Sums`). The coefficient of `S` is at most `A θ^|S| |S|!` for every `θ > 0`, and a minor is at most the product of
the row sums. So the sum over all `S` that contain a given set `P` is `O(n^-|P|)`, by a geometric series.

**6. Two points** (`Corr`, `Pair`, `Resid`, `Rho`). The sums with one or two rows removed are compared by inclusion and exclusion over the sites that are hit.

**7. The end for two edges without a common end** (`Ident`, `Core`, `Gapineq`, `GapPos`, `ListGap`, `ListPos`). `qe qf - q0 qef` is the square of `K` plus a sum over the pairs of an end
of `e` and an end of `f`, plus a remainder. If `n² wbar + κ` is at least a suitable constant `C₀`, the main terms exceed the remainder by at least `n^-6`.

**8. Two edges with a common end** (`Offdiag`, `Incident`). The library `ForestCorrelations` proves the Rayleigh inequality of the matrix forest polynomial at every real symmetric matrix. It is
used at the diagonal matrix of the loads with a small number added at the two entries `(a, b)` and `(b, a)`. Because of the path from `a` to `b` this makes the inequality strict.
In the dense graphs considered here such a path always exists.

**9. The theorems** (`Theorems`, `StrictTheorems`, `SimpleGraphs`, `Eigenvalue`, `PaperForm`). The steps are put together for multigraphs, and the result is translated into Mathlib's words.

## Contents

- `Dense.lean`: the statements written out, large complete graphs as an instance, and the axioms.
- `Dense/Statements.lean`: the statements and their definitions.
- `Dense/PaperForm.lean`: the proofs of Theorems 1.1 (a) and 2.1 from the general statements. `Dense/StrictTheorems.lean`, `Dense/Incident.lean`: the proofs of the general
  statements with `<` from the other files. `Dense/Theorems.lean`: the same with `≤`.
- `Dense/CompleteGraphs.lean`, `Dense/Examples.lean`: graphs that satisfy the hypotheses.
- `ForestCorrelations/`: 41 files of the Lean library of Kortchemski et al., with its licence; see [PORT.md](PORT.md). It provides the definitions of the random forest for multigraphs and the
  Rayleigh inequality that is used for two edges with a common end.

The Lean proof was written by agents running Anthropic's Claude Opus 5.6.
