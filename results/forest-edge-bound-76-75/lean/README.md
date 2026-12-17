# Lean proof of the 76/75 bound

Two theorems, in `Full/Bound7675.lean` and `Full/Simple.lean`, with no hypotheses beyond the ones shown:

```lean
theorem Full.edge_bound_7675 {V E} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ)
    (hw : ∀ e, 0 ≤ w e) (e f : E) (hef : e ≠ f) :
    prob G w (fun F => e ∈ F ∧ f ∈ F) ≤
      (76 / 75) * prob G w (fun F => e ∈ F) * prob G w (fun F => f ∈ F)

theorem Full.bound_7675_simple (w : Sym2 V → ℝ) (hw : ∀ g, 0 ≤ w g) (e f : Sym2 V)
    (he : e ∈ G.edgeFinset) (hf : f ∈ G.edgeFinset) (hef : e ≠ f) :
    Zd G w ∅ * Zd G w {e, f} ≤ (76 / 75 : ℝ) * (Zd G w {e} * Zd G w {f})
```

The first is about finite loopless multigraphs, with the definitions of `ForestCorrelations/Model.lean`: `prob` is the
probability under the random spanning forest with edge weights `w`. The second is about finite simple graphs, with the
definitions of `Statement.lean`: `Zd G w S` sums, over the forests containing `S`, the product of the weights of the
other edges. To check the statements, read those two files; everything else is checked by Lean.

## Build

With [elan](https://github.com/leanprover/elan) installed, in this folder:

```bash
lake exe cache get
```

```bash
LEAN_NUM_THREADS=1 lake build
```

The build takes 35 to 55 minutes on a laptop, with about 2.4 GB of memory. `LEAN_NUM_THREADS=1` compiles one file at a time;
without it several certificate files are compiled together and need much more memory. The last module prints the two
statements and their axioms, which are `propext`, `Classical.choice` and `Quot.sound`.

## Contents

- `ForestCorrelations/`: the Lean library of Kortchemski et al., ported to Lean v4.36.0 (see [PORT.md](PORT.md)). It provides
  the definitions, the matrix stability theorem, the three-point and pairing inequalities and the case of edges with a
  common vertex.
- `USF/`: inequalities (3) and (4) of the note, Proposition 4.1 of Kortchemski et al. and the certificate, for abstract
  weights of the fifteen partitions of four terminals. The 74 cells are checked by the Lean kernel (`decide +kernel`).
- `Full/`: the link between the two, and the final theorems. `Full.lean` prints their statements and axioms.
- `Statement.lean`: definitions for finite simple graphs.
