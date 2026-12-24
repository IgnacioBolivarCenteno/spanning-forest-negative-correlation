# Lean proof of the inequality for the three pairings

The folder proves Theorem 1 (the inequality, with the square roots) and Corollaries 2, 3 and 4 of [the paper](../note.pdf).

**Not proved here:** the cases of equality (the last sentence of Theorem 1, and Proposition 7) and the example of Section 4.

## What to read

Lean checks the proofs. What remains for a reader is to see that the statements say what they should. They are in
`ThreeGaps/Statement.lean`, about 110 lines, and use the definition of the random forest in `ForestCorrelations/Model.lean`:

```lean
structure Network (V : Type u) (E : Type v) where        -- a finite graph; parallel edges allowed, no loops
  src : E → V
  dst : E → V
  loopless : ∀ e, src e ≠ dst e

def Link (e : E) (x y : V) : Prop :=                     -- e joins x and y
  (G.src e = x ∧ G.dst e = y) ∨ (G.src e = y ∧ G.dst e = x)

def Conn (F : Finset E) : V → V → Prop :=                -- x and y are connected by edges of F
  Relation.EqvGen (fun x y => ∃ e ∈ F, Link G e x y)

def IsForest (F : Finset E) : Prop :=                    -- no edge of F lies on a cycle of F
  ∀ e ∈ F, ¬ Conn G (F.erase e) (G.src e) (G.dst e)

def mass (P : Finset E → Prop) : ℝ :=                    -- total weight of the forests with the property P
  ∑ F ∈ (Finset.univ : Finset E).powerset.filter (fun F => IsForest G F ∧ P F), ∏ e ∈ F, w e

def prob (P : Finset E → Prop) : ℝ := mass G w P / mass G w (fun _ => True)
```

So `prob G w P` is the probability that the random forest `F`, chosen with probability proportional to `∏ e ∈ F, w e`, has the
property `P`. From `ThreeGaps/Statement.lean`:

```lean
/-- `i` and `j` are connected in the graph that consists of `F` and one new edge `kl`. -/
def ConnWith (F : Finset E) (k l i j : V) : Prop :=
  Relation.EqvGen (fun x y => (∃ e ∈ F, Link G e x y) ∨ (x = k ∧ y = l)) i j

/-- A new edge `ij` and a new edge `kl` can both be added to the forest `F` without making a cycle. -/
def CanAddBoth (F : Finset E) (i j k l : V) : Prop :=
  ¬ Conn G F i j ∧ ¬ ConnWith G F i j k l

def pConn (i j : V) : ℝ := prob G w (fun F => Conn G F i j)

def gap (i j k l : V) : ℝ :=
  prob G w (fun F => ¬ Conn G F i j) * prob G w (fun F => ¬ Conn G F k l)
    - prob G w (fun F => CanAddBoth G F i j k l)

def spread (a b c d : V) : ℝ :=
  let u := Real.sqrt (pConn G w a b * pConn G w c d)
  let v := Real.sqrt (pConn G w a c * pConn G w b d)
  let t := Real.sqrt (pConn G w a d * pConn G w b c)
  (u - v) ^ 2 + (v - t) ^ 2 + (t - u) ^ 2

/-- Every finite graph with weights `≥ 0` and any four vertices, equal or not, adjacent or not. -/
def Theorem1 : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ),
    (∀ e, 0 ≤ w e) → ∀ a b c d : V,
    spread G w a b c d ≤ gap G w a b c d + gap G w a c b d + gap G w a d b c

/-- `P(e in F) P(f in F) - P(e and f in F)`, for two edges `e`, `f` of the graph. -/
def deficit (e f : E) : ℝ :=
  prob G w (fun F => e ∈ F) * prob G w (fun F => f ∈ F) - prob G w (fun F => e ∈ F ∧ f ∈ F)

/-- The same for six edges of the graph. -/
def Theorem1Edges : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ),
    (∀ e, 0 < w e) → ∀ (a b c d : V) (e₁ f₁ e₂ f₂ e₃ f₃ : E),
    Link G e₁ a b → Link G f₁ c d → Link G e₂ a c → Link G f₂ b d → Link G e₃ a d → Link G f₃ b c →
    spread G w a b c d ≤ deficit G w e₁ f₁ / (w e₁ * w f₁) + deficit G w e₂ f₂ / (w e₂ * w f₂)
      + deficit G w e₃ f₃ / (w e₃ * w f₃)

theorem theorem1 : Theorem1
theorem theorem1_edges : Theorem1Edges
```

`Corollary2`, `Corollary3` and `Corollary4` are in the same file. In `Corollary4` a "new" edge is an edge that has weight 0 in the
symmetric graph.

## Contents

| File | What it contains |
|---|---|
| `ThreeGaps/Statement.lean` | the definitions and the five statements |
| `ThreeGaps/Inequality.lean` | the inequality for eleven real numbers (Steps 3 to 5 in Section 2 of the paper); Mathlib only |
| `ThreeGaps/Forest.lean` | the coefficients of the forest polynomial at four vertices, and the inequality for forests |
| `ThreeGaps/Main.lean` | Theorem 1, its version for edges, Corollaries 2 and 3 |
| `ThreeGaps/Symmetry.lean` | Corollary 4 |
| `ThreeGaps.lean` | compares the theorems with the statements and prints the axioms |
| `ForestCorrelations/` | 19 files of the library of Kortchemski et al., with its licence; see [PORT.md](PORT.md). They provide the definitions and the theorem `forestPolynomial_Rayleigh`, which takes the place of Lemmas 5 and 6 of the paper |

Apart from these files the folder needs only Mathlib.

## Build

With [elan](https://github.com/leanprover/elan) installed, in this folder:

```bash
lake exe cache get
```

```bash
lake build
```

The first command downloads the compiled Mathlib library. `ThreeGaps.lean` prints the axioms, which are `propext`,
`Classical.choice` and `Quot.sound`. There is no `sorry`, and `native_decide` is not used.

How it was checked on 2026-12-24: all 25 files were compiled from zero, one after the other, with Lean 4.36.0 against Mathlib v4.36.0,
in less than two minutes and with less than 1 GB of memory. The files were compiled with `lean` directly. `lake build` was then run in a copy of this folder,
offline with Mathlib v4.36.0 already installed, and compiled all 25 files; `lake exe cache get` was not run in this folder.

The files in `ThreeGaps/` were written by agents running Anthropic's Claude Opus 5.6.
