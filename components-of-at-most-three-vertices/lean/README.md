# Lean proof of the two theorems on components with at most three vertices

`Three.main1` is Theorem 1.1 and `Three.main2` is Theorem 1.2 of [the paper](../note.pdf) (Theorems 1 and 2 of
[the README](../README.md) of the folder above). Both are proved without further hypotheses.

```lean
theorem main1 : Theorem1.{u, v}
theorem main2 : Theorem2.{u, v}

/-- Theorem 1.1: every component of `G` without the four ends has at most three vertices. -/
def Theorem1 : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ), (∀ g, 0 ≤ w g) →
    ∀ e f : E, [G.src e, G.dst e, G.src f, G.dst f].Nodup →
    (∀ x ∉ ends G e f, (component G w (ends G e f) x).ncard ≤ 3) →
    prob G w (fun F => e ∈ F ∧ f ∈ F) ≤ prob G w (fun F => e ∈ F) * prob G w (fun F => f ∈ F)

/-- Theorem 1.2: every component that is adjacent to all four ends has at most three vertices. -/
def Theorem2 : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ), (∀ g, 0 ≤ w g) →
    ∀ e f : E, [G.src e, G.dst e, G.src f, G.dst f].Nodup →
    (∀ x ∉ ends G e f, (∀ a ∈ ends G e f, AdjacentTo G w (ends G e f) x a) →
      (component G w (ends G e f) x).ncard ≤ 3) →
    prob G w (fun F => e ∈ F ∧ f ∈ F) ≤ prob G w (fun F => e ∈ F) * prob G w (fun F => f ∈ F)
```

The definitions they use, from `ThreeVertices/MainStatements.lean`:

```lean
/-- The four ends of `e` and `f`. -/
noncomputable def ends (G : Network V E) (e f : E) : Finset V := {G.src e, G.dst e, G.src f, G.dst f}

def component (G : Network V E) (w : E → ℝ) (S : Finset V) (x : V) : Set V := {y | Reach G w S x y}

def AdjacentTo (G : Network V E) (w : E → ℝ) (S : Finset V) (x a : V) : Prop :=
  ∃ y ∈ component G w S x, ∃ g, 0 < w g ∧ Link G g y a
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

def Reach (S : Finset V) (x y : V) : Prop :=
  x ∉ S ∧ y ∉ S ∧
    Relation.EqvGen (fun i j => i ∉ S ∧ j ∉ S ∧ ∃ e, 0 < w e ∧ Link G e i j) x y

def mass (P : Finset E → Prop) : ℝ :=
  ∑ F ∈ (Finset.univ : Finset E).powerset.filter (fun F => IsForest G F ∧ P F),
    ∏ e ∈ F, w e

def prob (P : Finset E → Prop) : ℝ := mass G w P / mass G w (fun _ => True)
```

So `G` is a finite multigraph without loops, `prob` is the probability under the random spanning forest with edge
weights `w`, and the four ends of `e` and `f` are distinct. This is slightly more general than the paper: parallel
edges are allowed, and so are edges of weight 0, which count as absent in `component` and `AdjacentTo`. To check the
statements, read `ThreeVertices/MainStatements.lean` and `ForestCorrelations/Model.lean`; everything else is checked
by Lean.

## Build

The package uses the one in `../../forest-edge-bound-76-75/lean`, so both folders are needed, in the places they have
in the repository. With [elan](https://github.com/leanprover/elan) installed, in this folder:

```bash
lake exe cache get
```

```bash
LEAN_NUM_THREADS=1 lake build
```

The build compiles 178 files, 88 of them from the package of the 76/75 bound. With `LEAN_NUM_THREADS=3` in place of 1 it
took 41 minutes on a laptop that was also running other jobs, with at most 4.8 GB of memory in all; a single file needs up
to 3.7 GB. The build folders take up to about 2 GB. `LEAN_NUM_THREADS=1` needs the least memory and takes longer. The last
module, `ThreeVertices.lean`, prints the two statements and their axioms, which are `propext`, `Classical.choice` and
`Quot.sound`. Many polynomial identities are checked by evaluation in the Lean kernel (`decide +kernel`); `native_decide`
is not used.

## The route of the proof

The Lean proof has the same plan as the paper: tables of 15 numbers, a polynomial of degree 5, good tables, gluing,
and negative correlation from a good table. Two parts follow a different route.

- *Gluing* (Theorem 4.1 of the paper): steps 5 to 10 below are an algebraic proof. It uses neither the comass
  inequality nor the determinants of Section 4 of the paper, and no rotations, singular values or square roots of
  matrices.
- *Pieces with at most three inner vertices* (Theorem 9.1 of the paper): steps 11 to 18 are a shorter argument. It
  starts from a closed formula for one graph, applies the cube theorem only where the polynomial is positive on the
  open faces, and does not use the gluing theorem, the witnesses of Lemma 9.2 or a count of dimensions.

Theorem 1.1 is deduced from Theorem 1.2 in Lean; in the paper it has a proof of its own that does not need step 19.

The outline follows, with the files for each step. Vectors are columns in R^3, `<X,Y> = tr(X^T Y)`, `cof M` is the
matrix of signed minors, so `M (cof M)^T = det M`, and `[x]` is the matrix with `[x] y = x × y`. PD means positive
definite. Some letters have one meaning in steps 3 to 10 and another in steps 11 to 18.

**1. Tables and good tables** (`Criterion/Defs`, `ThreeVertices/Defs`, `GoodTables`, `TableProduct`, `Graphs/`). The
table of a graph with four terminals 0, 1, 2, 3 gives, for each of the 15 partitions of the terminals, the total
weight of the forests that induce it. If two graphs share only terminals, the table of the union is the product of the
tables (Lemma 2.1): a product of two partitions is their join if the ranks add, and 0 otherwise. `D0` is the entry at
the partition into single terminals, and `T ⊕ w` is `T` with six edges of weights `w_ij` between terminals added.
`Phi` is the polynomial of degree 5 of Section 2 of the paper (`Ph` in Lean). `Phi(T ⊕ w)` has degree at most 1 in
each `w_ij`, so it has 64 coefficients. `T` is *good* if `D0 > 0` and `Phi(T ⊕ w) ≥ 0` for all `w ≥ 0`; equivalently,
the 64 coefficients are nonnegative. Good tables are closed under limits with `D0 > 0`, under permutations of the
terminals and under adding terminal edges, and then `Phi` does not decrease; if all six added weights are positive,
then `Phi > 0`, because the coefficient of the product of the six weights is `4 D0^5`. A table is *strict* if it is
good and `Phi > 0`. For the table of no edges `Phi(1 ⊕ w) = 4 ∏ w_ij`.

**2. The matrix criterion** (library `Criterion`). Let `T` have nonnegative entries, `D0 > 0` and positive pair
marginals `P_ij` (`P_S`: total weight of the partitions in which `S` lies in one block; `Z`: total weight; `H_i`: the
marginal of the three terminals other than `i`). Put `h_i = H_i sqrt(Z / (P_jk P_jl P_kl))` and
`c_k = -d_k / (2 sqrt(A_i A_j))`, with `A_k`, `d_k` as in the paper, but without the division by `Z`. These seven
numbers determine the sign of `Phi = 4 A_1 A_2 A_3 Omh / Z`, where `Omh` is a polynomial in them. Let `Reg` be the
open set where `h_i^2 < 1` for all `i`, `1 - h_i^2 - h_j^2 - c^2 - 2 h_i h_j c > 0` for the six pairs `ij` (`c` the
number of the pair), and `Omh > 0`. A path with `Omh > 0` cannot leave `Reg`, since the closed conditions and
`Omh > 0` imply the open ones; adding a terminal edge does not leave it either, because `Phi` increases there. Hence
the 64 coefficients are nonnegative if and only if the seven numbers lie in the closure of `Reg`
(`allSigns_iff_closure`): for one direction, two paths with `Phi > 0` lead from a complete graph with equal weights to
`T` with small weights added; for the other, `T` is a limit of tables whose numbers lie in `Reg` and whose pair
marginals stay positive when terminal edges are added (`Criterion/Sufficiency`). For `h_0 < 1` the condition says that
a Hermitian `3 x 3` matrix is positive semidefinite (`criterion_lt`). It is the matrix (5.2) of the paper divided on
both sides by `sqrt A_i`; its determinant is `sqrt(1 - h_0^2) Omh`. The case `h_0 = 1` is `criterion_one`, and
`h_0 > 1` does not occur for a good table (`h_le_one`).

**3. Normal form** (`NormalForm/`). Let `D0 = 1`, and let `(a, A, B, D, Y)` be the data (3.2) of the paper: a number
and four `3 x 3` matrices, linear in the reduced coordinates, `A`, `B` symmetric. The data of a product of tables are
the sums of the data. Let `j = (1,1,1)` and, for `det B ≠ 0`,

```text
δ = det B,  α = 1 + j^T B j,  Δ = B + (Bj)(Bj)^T,  S = cof Δ,  κ = det Δ = α δ,  so det S = κ^2,
X = D B / δ,  r = (cof D + Y B) / δ,  U = A - X S X^T,  h = a + <X S, r> - κ det X,
Psi = det U - <U, r S r^T> + 2 κ det r - h^2.
```

Then `Phi(T) = 4 det B · Psi`. This is Proposition 3.1 without square roots. Proof: the denominators cancel, so
`det B · Psi` is a polynomial in the reduced coordinates and the `a_ij`. `Phi` does not change in the direction `J` of
Proposition 2.2(c), so one coordinate can be put equal to 0. Both sides have degree at most 1 in each of the six
coordinates `a_ij`, so 64 values of these suffice; in two further variables six values suffice; the remaining
identities are tested at one point with large integer coordinates, which is enough because a polynomial that vanishes
there, with a bound on its coefficients, is zero (`Criterion/PolynomialTest`).

**4. Path lemma and pendant move** (`Path/`). This is for real tables, with entries of any sign. Call `T` (with
`D0 = 1`) regular if `B` and `U` are PD and `(r S r^T)_33 < (cof U)_33`. If `U`, `S` are PD and
`c = (cof U)_33 ≥ (r S r^T)_33`, then `c Psi ≤ det U (c - (r S r^T)_33)` and `Psi ≤ det U`. So a limit of regular
tables with `Phi > 0` is regular: `B` and `U` stay PD because `0 < Phi ≤ 4 det B det U` and `U ≤ A`, and the last
inequality stays strict because `Psi > 0`. Regularity is an open condition, so along a path with `D0 > 0` and
`Phi > 0` it holds everywhere or nowhere. A good table with `Phi > 0` is regular: add weight 1 at all six pairs, which
makes `B` PD (see step 5), and then large weights at 12, 13, 23, which are added to the diagonal of `U`. The result is
regular, and the weights can be removed along a path, first the large ones and then the others; `Phi > 0` on it
because the table is good. A table with `Phi > 0` that is regular in every order of the terminals is good: adding `s`
to the weight at 12 adds `s` to `U_33`, so `Psi` grows by `s ((cof U)_33 - (r S r^T)_33)`. So `Phi` stays positive,
and the table stays regular in every order. Every other pair is moved to 12 by a permutation. This gives the *path
lemma* (Corollary 3.6): on a path with `D0 > 0` and `Phi > 0`, if one end is good then all tables are. Also
`T(01) + T(02) + T(03) ≥ 0` for a good table with `D0 = 1`, since this is `j^T B j`. *Pendant move* (Lemma 6.2): let
`ET` be `T` with terminal 0 forgotten and put back as an isolated terminal. Then
`Phi(λ ET + μ (T - ET)) = λ^2 μ^3 Phi(T)`, and by the path lemma `ET + e T` is good for `e ≥ 0` if `T` is good with
nonnegative entries.

**5. Gluing: retained data** (`TwoVector/Retained`). Call data *retained* if `B` and `U` are PD,
`(r S r^T)_33 < (cof U)_33` and `Psi ≥ 0`. If `T` is good, `D0 = 1` and all `v_ij > 0`, then the data of `T ⊕ v` are
retained. Proof: all 64 coefficients of `T ⊕ v` are positive. The weights at 12, 13, 23 are added to the diagonal of
`A`, those at 0i to the diagonal of `B`. The coefficients that contain `w_12 w_13 w_23` are 4 times the principal
minors of `B`, so `B` is PD. The coefficients of `w_12 w_13` and of `w_12` in `Psi` give `U_11 > 0` and
`c := (cof U)_33 > (r S r^T)_33`. Suppose `det U ≤ 0`. Add `τ = -det U / c` to `U_33`. This does not decrease `Psi`,
and now `det U = 0`, so `U = t1 t1^T + t2 t2^T` with `c = (t11 t22)^2`. With `S = Q Q^T` and `a1, a2, a3` the images
of `t1, t2, e3` under `(r Q)^T` one gets `<U, r S r^T> = |a1|^2 + |a2|^2`, `|a3|^2 < c` and
`|κ det r| = |det(a1,a2,a3)| / sqrt c ≤ |a1| |a2|`, so `Psi ≤ 0`, a contradiction with `Phi > 0`.

**6. Gluing: the two-vector inequality** (`TwoVector/Inequality`). On pairs `g = (e, x)` of vectors put

```text
q(g, g') = e^T U e' + x^T S x',     wedge(g1, g2) = q(g1,g1) q(g2,g2) - q(g1,g2)^2,
phi(g1,g2,g3) = κ det(x1,x2,x3) + h det(e1,e2,e3) - Σ over cyclic (a,b,c) of (e_a × e_b)^T r S x_c.
(TV)   phi(g1,g2,g3)^2 ≤ wedge(g1,g2) q(g3,g3)   for all g1, g2, g3.
```

Let `S` and `U` be PD, `κ > 0`, `det S = κ^2`. If `(r S r^T)_33 < (cof U)_33` and `Psi ≥ 0`, then (TV) holds.
Conversely, if `phi^2 ≤ det Gram_q(g1,g2,g3)` always, then `Psi ≥ 0`. Proof: by Cholesky factors one may take
`U = S = 1`, `κ = 1`; then `r` becomes a matrix `R` with rows `R1, R2, R3`, and `σ = 1 - |R3|^2 > 0`, and `Psi`
becomes `ψ = 1 - |R|^2 + 2 det R - h^2`, up to the factor `det U`. For `g1 = (e1, p)`, `g2 = (e2, q)` with basis
vectors `e1, e2`, `phi(g1,g2,g3)` is the scalar product of `g3` with a vector `F` orthogonal to `g1` and `g2`. With
`k = h - R1·p - R2·q` and `t = 1 - k h/σ`, the number `wedge(g1,g2) - |F|^2` equals
`σ t^2 + |m|^2 - (m·R3)^2 + σ |n|^2 + k^2 ψ/σ`, where `m = p + q × R3 + k (R1 + (R3·R1) R3/σ)` and
`n = q + k (R2 - R3 × R1)/σ`, so it is nonnegative. By the Gram determinant of `g1, g2, g3, F`,
`phi^2 ≤ det Gram(g1,g2,g3)`. Both sides scale in the same way under linear combinations of the triple, so this holds
for all triples with independent first parts, and by a limit for all. Finally `det Gram ≤ wedge(g1,g2) q(g3,g3)`. For
the converse take `g3 = F`: then `|F|^2 ≤ wedge(g1,g2)` for all `p, q`. At `p = q = 0` this gives `σ ≥ h^2`. If
`σ > 0`, homogenise: with `k = λ h - R1·p - R2·q` and `t = λ - k h/σ` the expression above is nonnegative for all
`λ, p, q`. At `λ = h/σ`, `q = -(R2 - R3 × R1)/σ`, `p = -q × R3 - R1 - (R3·R1) R3/σ` one gets `k = (σ - ψ)/σ`, and the
expression equals `(σ - ψ) ψ/σ^2`. If `ψ < 0`, this would be negative. So `ψ ≥ 0`. If `σ = 0`, the inequality forces
`h = 0`, `R2 = R3 × R1`, `R3·R1 = 0`, and `ψ = 0`.

**7. Gluing: merge identities** (`Merge/Identities`, `TwoVector/Forms`). Take two sets of data with `B_1`, `B_2` PD,
and their sum (no index). For `det P > 0` the change `(B, D, Y, j) → (P^T B P, D cof P, Y cof P, P^{-1} j)` in both
sets does not change `U`, `h`, `Psi`, `r S r^T`. By Gram-Schmidt one can reach `Δ_1 = 1` and `j = (0, 0, J)`, `J > 0`.
Put `ρ = Δ_2`, `C = cof ρ = S_2`, `L = (tr ρ) 1 - ρ`, `γ = 1/(α_1 α_2)`, `Θ = α γ = 1 - γ^2 |j|^2 (j^T ρ j) > 0`,
`Λ = j^T ρ L j > 0`, and

```text
π_1(v) = (α v - (j·v) B_2 j)/α_1,     π_2(v) = (α v - (j·v) B_1 j)/α_2.
```

Write an element for the sum as `c = (e, X^T e + v)`, and let `g_i = (e, X_i^T e + π_i(v))`, with second parts `x` for
`i = 1` and `y` for `i = 2`. Then

```text
(M1)  q(c, c') = q_1(g_1, g_1') + q_2(g_2, g_2') + Θ v^T L v' + γ^2 Λ (j·v)(j·v').
(M2)  If v1·j = v2·j = 0, v1 × v2 = ν j and v3 = w, then
      phi(c1,c2,c3) = phi_1 + phi_2 + Θ ν (ρj · x3 + Cj · y3) + Θ w·t + γ (w·j)(om - Θ Λ ν),
      t = (ρ x1 + C y1) × v2 - (ρ x2 + C y2) × v1,     om = j · (x1 × C y2 - x2 × C y1).
```

In Lean `ρ, C, γ, Θ, Λ, L, π_1, π_2` are `mrho, mC, mga, mTh, mLam, S2of, mpi₁, mpi₂`. Both identities are proved by
sorting the terms by the vectors that occur in them. Each part is an identity modulo two relations between the entries
of `B_1`, `J` and `γ`. By (M1), `U` of the sum is PD if `U_1` and `U_2` are.

**8. Gluing: the key lemma** (`Merge/KeyLemma`). Let `ρ` be PD, `N` a matrix with `N_33 = 0`, and `Y` a matrix with
third column 0 (in steps 8 and 9, `Y` is not the matrix of the data). Then

```text
KK(N, Y) = I(N) + 2 (tr N tr Y - tr(N Y)) + J(Y) ≥ 0,
I(N) = tr(N L N^T) - 2 <ρ, cof N>,     J(Y) = (tr(Y^T ρ Y L) - 2 <C, cof Y>) / det ρ.
```

Proof: `I(M) ≥ 0` for every `M`: it is linear in `ρ`, and for `ρ = l l^T` it is a multiple of a sum of squares. Since
`N_33 = 0`, the middle term is `2 <N, G>` with `G = (tr Y) 1 - Y^T - 2 (tr Y) E_33`, which has trace 0. With
`N' = (L G + cof(ρ + G) - cof ρ - cof G)/tr C` one has `I(N) + 2 <N, G> = I(N + N') - <N', G>`. The rest,
`J(Y) - <N', G>`, is a quadratic form in the entries `f_11, f_12, f_21, f_22, a = f_31, b = f_32` of `f = ρ Y`. Write
`ρ = [[p, o, r], [o, q, s], [r, s, k]]`, `g1 = q + k`, `g2 = p + k`, `d = g1 g2 - o^2 > 0`. Then

```text
det ρ · tr C · (J(Y) - <N', G>) = s1^2 + d s2^2 + (det L / d)(g1 a^2 - 2 o a b + g2 b^2),
s1 = g1 f_11 - o (f_12 + f_21) - ((g1 g2 - 2 o^2)/g1) f_22 - r a + (s + 2 o r/g1) b,
s2 = f_12 + f_21 - (2 o/g1) f_22 - ((g1 s + o r)/d) a - ((r (d - o^2) - o s g1)/(g1 d)) b,
```

and `det L > 0`, so all terms are nonnegative.

**9. Gluing: the master identity** (`Merge/MixedTerms`, `MasterIdentity`, `MergedInequality`). For `v1·j = v2·j = 0`,
`v1 × v2 = ν j`, `v3 = w`, put
`MX_{P,S}(a1,a2; b1,b2) = |a1|_P^2 |b2|_S^2 + |a2|_P^2 |b1|_S^2 - 2 (a1^T P a2)(b1^T S b2)`, where
`|a|_P^2 = a^T P a`, and `μ = e1 × e2`, `N = x1 v2^T - x2 v1^T + [w]`, `Y = (C y1) v2^T - (C y2) v1^T`,
`Z = x1 (C y2)^T - x2 (C y1)^T + (Θ ν + γ (w·j)) [j] C`. Then

```text
(MI)  wedge(c1,c2) + q(c3,c3) - 2 phi(c1,c2,c3) =
        wedge_1(g1,g2) + q_1(g3',g3') - 2 phi_1(g1,g2,g3')     with g3' = g3 - (0, Θ ν ρ j)
      + wedge_2(g1,g2) + q_2(g3',g3') - 2 phi_2(g1,g2,g3')     with g3' = g3 - (0, Θ ν j)
      + Θ (MX_{U1,L}(e1,e2; v1,v2) + 2 ν μ^T r_1 ρ j) + Θ (MX_{U2,L}(e1,e2; v1,v2) + 2 ν μ^T r_2 C j)
      + MX_{U1,U2}(e1,e2; e1,e2) + MX_{U1,C}(e1,e2; y1,y2) + MX_{1,U2}(x1,x2; e1,e2)
      + tr(Z C^{-1} Z^T) + Θ KK(N, Y).
```

Every line is nonnegative. The first two are (TV) for the two sets with the inequality of the arithmetic and geometric
mean. In the third, (TV) at `(e1,0), (e2,0), (0, ρ j)` or `(0, j)` bounds the linear term, `MX_{P,S} ≥ 2 sqrt(W W')`
with the Gram determinants `W`, `W'` of the two pairs, and `cof L = ρ^2 + C + ρ L` compares `ν^2 |ρ j|^2` and
`ν^2 j^T C j` with the Gram determinant of `v1, v2`. The terms `MX` are squares. For the last, step 8 applies:
`N_33 = 0` and `Y j = 0`, because `v1` and `v2` are orthogonal to `j`. Replacing `c3` by multiples gives
`phi^2 ≤ wedge(c1,c2) q(c3,c3)` for the sum whenever `v1·j = v2·j = 0`.

**10. Gluing: conclusion** (`TwoVector/Forms`, `GluingTheorem`). For any triple, linear combinations that do not
change `phi` and the Gram determinant bring it to `v1·j = v2·j = 0`. Apply step 9 with `c3` replaced by its part
orthogonal to `c1, c2`, multiplied by `wedge(c1,c2)`: this gives `phi^2 ≤ det Gram_q(c1,c2,c3)`. By the converse in
step 6, `Psi ≥ 0` for the sum, so `Phi = 4 det B Psi ≥ 0`. For good `T1`, `T2` with `D0 = 1` apply this to `T1 ⊕ v`
and `T2 ⊕ v'` with positive weights; their product is `(T1 T2) ⊕ (v + v')`. So `Phi((T1 T2) ⊕ w) ≥ 0` for all positive
`w`, and by continuity for `w ≥ 0`: `T1 T2` is good (Theorem 4.1).

**11. The base graph** (`Hubs/SymmetryAndBase`). Three inner vertices without edges between them; the inner vertex `k`
(`k = 0, 1, 2`) is joined to all terminals except `k`; any terminal edges. This table is strict. Reduced coordinates
add over the three inner vertices, and only the `a_ij` and `t_0, t_1, t_2` (at the partitions `123|0`, `023|1`,
`013|2`) are not zero. For such a table with `D0 = 1`, and `{i, j, k} = {0, 1, 2}`, put

```text
A_k = a_ij - t_k,   r_k = t_k^2 / A_k,   T_k = t_k + r_k,   b_i = a_3i - t_j - t_k - r_j - r_k.
Phi = 4 A_0 A_1 A_2 [ b_0 b_1 b_2 + 2 T_0 T_1 T_2 - Σ_k (T_k^2 + r_k) b_k ].
```

(In Lean the formula is stated without division.) Split `b_i = p_ji + p_ki` into the contributions of the two inner
vertices `j`, `k` joined to `i`, with the terminal edges distributed in any way. From the weights one computes
`A_k > 0`, `p_ki > 0` and `p_ki p_kj ≥ T_k^2 + r_k`. As
`b_0 b_1 b_2 = Σ_k p_ki p_kj b_k + p_01 p_12 p_20 + p_02 p_10 p_21`, the bracket is positive.

**12. Strict convexity on a fibre** (`Correlation/FibreConvexity`). Let `T` and `T_1, ..., T_n` have nonnegative
entries, `D0 > 0` and positive pair marginals, and let them agree after terminal 0 is forgotten. Suppose
`T - ET = Σ μ_a (T_a - ET_a)` with `μ_a ≥ 0`, all `T_a` good, and one with `μ_a > 0` strict. Then `T` is strict.
Proof: `h_0` depends only on the common part, and `h_0 < 1`, since `h_0 = 1` gives `Phi = 0`. The matrix of step 2,
multiplied on both sides by `sqrt A_i`, is linear in `T - ET`. So it is a sum of positive semidefinite matrices, one
of which is PD; its determinant is positive, and `criterion_lt` applies.

**13. Two hubs** (`Hubs/`). Let `β` be a strict table with nonnegative entries and positive pair marginals on the
vertices `h1, h2, 2, 3`, and join new terminals 0 and 1 to `h1`, `h2` with weights `U_i x_i` and `U_i (1 - x_i)`,
where `U_i > 0` and `0 < x_i < 1`. The resulting table is strict (compare Proposition 6.4). Put `p(x) = Phi`,
`V_i = 1 + U_i`, `d_i = x_i (1 - x_i)/V_i`, `ε = (x_1 - x_2)^2`, `t = d_1 + d_2 + ε`. By step 15 with two hubs, `p`
has degree at most 6, `p(1 - x) = p(x)`, order 3 at `x = 0` and order 2 at the points with one coordinate `-1/U_i` and
the other 0. This forces

```text
p = t [ c0 d_1 d_2 + t (c1 d_1 + c2 d_2 + c3 ε) ].
```

First, on the side `x_2 = 0` the zeros leave a polynomial with two free coefficients, which fixes `c1` and `c3`, and
likewise on `x_1 = 0`. The difference to the form with these three coefficients vanishes on the four sides; what
remains after division is an even polynomial of degree 2 that vanishes at three known points, a multiple of `t`.
Signs: on the sides both terminals are attached by pendant moves, so `p > 0` there and `c1, c2, c3 ≥ 0`. Near the
corner `x = 0`, the leading term is `Phi` of a convex combination of two strict tables that agree without terminal 0,
positive by step 12; this gives `c0 + c1 + c2 + c1 s + c2/s > 0` for all `s > 0`. Inside, let `s = (d_1 + ε)/d_2` and
`s' = (d_2 + ε)/d_1`; then `s s' ≥ 1`, and `p/(t d_1 d_2) = c0 + c1 + c2 + c1 s + c2 s' + c3 ε t/(d_1 d_2) > 0`. The
path lemma from a side gives that the table is good. If `β` is only good, or weights are 0, the table is good by a
limit.

**14. Removing an edge between two inner vertices** (`Cube/RunCalculus`, `EdgeRemoval`). Let terminal 0 have exactly
the neighbours `i`, `j`, both inner, joined by an edge of positive weight. There are three other graphs: `Γ_i`, `Γ_j`,
where terminal 0 is placed at `i` or at `j`, with a new weight for the edge `ij`, and `Γ'`, without the edge `ij` and
with new weights at 0. In terms of parameters `a, b > 0` and `θ > 1` put

```text
S' = 1 + a + b,   u_i = a/(S' θ),   u_j = b/(S' θ),   S = 1/(1 - u_i - u_j),   e = a b/S'.
```

If the edges at 0 have the weights `S u_i`, `S u_j` and the edge `ij` has the weight `e - S u_i u_j`, let the edge
`ij` have the weight `e` in `Γ_i` and `Γ_j`, and the edges at 0 the weights `a`, `b` in `Γ'`. Let `T_i, T_j, T'` be
the three tables. Then `T/S`, `T'/S'`, `T_i`, `T_j` become the same table `E` when terminal 0 is forgotten and put
back, and

```text
T/S - E = θ^{-2} (T'/S' - E) + (1 - 1/θ) u_i (T_i - E) + (1 - 1/θ) u_j (T_j - E)
```

(compare Lemma 8.1). All positive weights at 0 and at the edge `ij` arise from some `a, b, θ`. So by step 12: if all
four tables have nonnegative entries and positive pair marginals, the three tables are good, and that of `Γ_i` or of
`Γ'` is strict, then the table of the graph is strict.

**15. The cube family** (`Cube/LinesInTheCube`, `CubeFamily`). Let three inner vertices `h_i` have any nonnegative
edges among them and to the terminals 2, 3, and join 0 and 1 to `h_i` with weights `U_i x_i` and `U_i (1 - x_i)`,
`U_i > 0`. Call the table `T(x)`, `x` in R^3, and `p(x) = Phi(T(x))`. Then: (F1) `p` has degree at most 6 and
`p(1 - x) = p(x)`: on a line `x = 1/2 + n v` the table is `n^2 R + n W + S + n^2 σ J` with `R` supported where 0 and 1
are connected, `W` antisymmetric and `S` symmetric under the exchange of 0 and 1, so Proposition 2.2(c), (d), applied
to `n^{-2}` times the table, bounds the degree; (F2) `p = O(|x|^3)` at 0; (F3) `p = O(|x - q_i|^2)` at `q_i`, the
point with `i`-th coordinate `-1/U_i` and the others 0. Both follow from `Phi(λ ET + μ (T - ET)) = λ^2 μ^3 Phi(T)`: at
0 the part `T - ET` vanishes, and at `q_i` the part `ET` vanishes. At `q_i` and at `1 - q_i` the table is not good: at
`q_i` its entries at the pairs 01, 02, 03 have the sum `-D0`, against step 4.

**16. A curve on which `p` is a cubic** (`Cube/CurveTools`, `Curve`). Let `V_i = 1 + U_i` and let `m_1, m_2, m_3` be
distinct. On the line of all `y` in R^3 with `Σ y_i = 0` and `Σ m_i y_i = 1 - Σ V_i` put, for `(i, j, k)` cyclic,

```text
P_i = V_i + m_i y_i,   σ_i = y_j P_k - y_k P_j,   α_i = (σ_j + σ_k - σ_i)/2,   Θ = α_i^2 + y_j y_k P_i  (the same for all i).
```

Where `Θ > 0` put `x(y) = 1/2 + c α`, `c = ±1/(2 sqrt Θ)`; then `x_i (1 - x_i) = c^2 y_j y_k P_i`. There is a
polynomial `C` of degree at most 3 on the line with `64 Θ^3 p(x(y)) = (y_1 y_2 y_3)^2 C`. Proof: by (F1) `p(1/2 + v)`
is a sum of forms of degree 0, 2, 4, 6 in `v`, so the left side is a polynomial `G` of degree at most 12 in a
parameter of the line. At a *pole*, a point with `y_i = 0`, one has `Θ > 0` and `x = q_i` or `1 - q_i`, so by (F3) `G`
has a double zero there; the three poles are different. At infinity `x` tends to `0` or to `(1,1,1)`, so by (F2) the
degree of `G` is at most 9. Divide.

**17. The cube theorem** (`Cube/CubeEnd`). *If `T(x)` is strict whenever exactly one coordinate is 0 or 1 and the
other two lie in (0,1), then `T(x)` is good in the open cube.* Given `x*` in the open cube, put
`m_i = x*_i (1 - x*_i) + V_i (x*_i - x*_j)(x*_i - x*_k)`. The points for which the `x*_i` are distinct and the `m_i`
are distinct are dense, so consider such a point. It lies on the curve of step 16 for these `m_i`, with
`y*_i = -1/((x*_i - x*_j)(x*_i - x*_k))`. Let `k` be the index of the middle coordinate and `i, j` the others. Then
`m_i, m_j > 0`, `y*_i, y*_j < 0` and `P_i, P_j < 0` at `y*`. Use the coordinates `a = -y_i`, `b = -y_j`, for which
`(m_i - m_k) a + (m_j - m_k) b = N := V_1 + V_2 + V_3 - 1 > 0`.

- Region (A): `a ≥ V_i/m_i`, `b ≥ V_j/m_j`. There `P_i, P_j ≤ 0`, `Θ > 0` and `x(y)` is in the closed cube. If exactly
  one of the two is an equality, `x(y)` lies on an open face, so `C > 0`. The point `y*` is inside (A).
- Region (B): `a ≥ 0`, `b > V_j/m_j`, or the same with `i`, `j` exchanged. There `Θ > 0`.
- On a segment in the region (B) from an end of (A) to the pole beyond it, `C` has a zero before the pole. Otherwise
  `p > 0` up to the pole, and by the path lemma and a limit the table at the pole is good, against step 15. The points
  `x(y)` here can lie outside the cube, which is why step 4 is for tables with entries of any sign.
- (O): if `m_i, m_j > m_k` and (A) has a point with both inequalities strict, then (A) is a segment of the line with
  one equality at each end, and `C` has a zero beyond each end, before the poles `b = 0` and `a = 0`.

It is enough to show that `C > 0` from an end of (A) to `y*`: then `p > 0`, and the path lemma from that end gives
that `T(x*)` is good. As `N > 0`, `m_i` and `m_j` are not both less than `m_k`. *Case 1*, `m_i, m_j > m_k`: by (O) the
cubic `C` has a zero on each side of the segment (A) and is positive at both ends of it. So the remaining factor, of
degree at most 1, has the same sign at both ends and hence on (A), and `C > 0` on (A). *Case 2*, `m_i > m_k > m_j` (or
`i`, `j` exchanged): then `a > V_i/m_i` whenever `b ≥ 0`, so (A) is the ray `b ≥ V_j/m_j`. Beyond its end there is a
zero with `-V_j/m_j < y_j < 0`. On the same line (O) applies with `j` as the middle index, since `m_i, m_k > m_j` and
`(m_i - m_j) V_i/m_i + (m_k - m_j) V_k/m_k < V_i + V_k < N`; it gives two more zeros, with `y_j > 0`. So `C` has its
three zeros on one side of the end of (A), is positive at that end, and therefore on the whole ray.

**18. All graphs with at most three inner vertices** (`Hubs/StrictPatterns`, `SmallPieces`, `ThreeInnerVertices`).
Such a table is good (Theorem 9.1). Terminal edges are added at the end, and weights 0 are limits, so take all edges
positive except the ones listed as missing. With one inner vertex: pendant moves. With two inner vertices, or if two
terminals miss the same inner vertex: step 13. "Strict" below also covers the pieces used in step 14: `S1`, one inner
vertex joined to all terminals, with three terminals pairwise joined, by a pendant move; `S2`, two joined inner
vertices, both joined to all terminals, and one terminal edge, by step 13. The patterns with three inner vertices, up
to the names of the vertices, are treated in this order; each is good, and all but the last are strict.

| Pattern | Good | `Phi > 0` |
|---|---|---|
| `B`: each inner vertex misses one terminal, three different ones | Step 11 without inner edges; then the inner edges are put in one at a time by step 14 | The same: `Γ'` is the previous graph |
| `D`, `D'`: two terminals miss the same inner vertex; in `D` a third terminal misses another inner vertex | Step 13, where `β` is a graph with one inner vertex, strict as `S1` | The same |
| `Q`: two inner vertices miss one terminal each, different ones | Step 17 for the other two terminals; the open faces have the patterns `B`, `D` | Step 14, with `Γ_i` of the form `S2` |
| `O1`: one edge between a terminal and an inner vertex is missing | Step 17 for two other terminals; faces `D'`, `Q` | Step 14, with `Γ_i` of the form `S2` |
| `O`: nothing is missing | Step 17; faces `O1` | Not needed |

In step 14 the graphs `Γ_i`, `Γ_j` have two inner vertices, so they are good; for `Q` and `O1` the graph `Γ'` has the
same pattern with one inner edge removed, and is good as a limit.

**19. A terminal without edges** (`Correlation/IsolatedQuintic`, `IsolatedTerminal`; Proposition 10.3). If no edge
meets terminal 0, the table is good, for any number of vertices. Let `T'` be `T` with the added weights
`w_12, w_13, w_23`. Then `Phi(T ⊕ w) = 4 D0^2 w_01 w_02 w_03 (P_12 P_13 P_23 - Z H_0^2)`, with the marginals of `T'`.
So the claim is `Pr(1, 2, 3 connected)^2 ≤ Pr(1, 2 connected) Pr(1, 3 connected) Pr(2, 3 connected)` in a random
forest (Lemma 10.2). The library `ForestCorrelations` proves that the forest polynomial with vertex weights is stable
and hence has the Rayleigh property (`forestPolynomial_Rayleigh`). With vertex weights that depend on a parameter `s`,
the Rayleigh inequality is a quadratic polynomial in `s` that is nonnegative for all real `s`, and its discriminant is
`4 Z (Z H_0^2 - P_12 P_13 P_23)`.

**20. Negative correlation** (`Correlation/NegativeCorrelation`; Proposition 5.4). Let `T` be the table of `G` without
`e` and `f`, with the ends of `e` as terminals 0, 1 and those of `f` as 2, 3. An edge between two terminals can be
added to a forest exactly if they are not connected, and this turns the claim into
`Z (W + F_1 - F_2 - F_3) ≤ P_01 P_23`, where `W` is the entry at `0123` and `F_k` the entry at `0k|rs` with
`{k, r, s} = {1, 2, 3}`. If `T` is good with positive pair marginals, step 2 gives `c_1^2 ≤ 1`, that is
`d_1 ≤ 2 sqrt(A_2 A_3) ≤ A_2 + A_3`, which is the claim. The general case is a limit, with small weights added at all
pairs.

**21. The theorems** (`GraphInduction`, `MainFromSteps`, `MainTheorems`). Remove `e` and `f`. The rest consists of
edges between the four ends and of one piece for each component of the graph without the ends. A piece whose component
is adjacent to all four ends has at most three inner vertices, so its table is good by step 18; a piece that misses an
end is good by step 19. By induction over the components and step 10 the product is good; edges between the ends keep
it good. Step 20 gives Theorem 1.2, and Theorem 1.1 is a special case.

## Contents

- `ThreeVertices/MainStatements.lean`: the two statements. `ThreeVertices.lean` prints them with their axioms.
- `ThreeVertices/Statements.lean`, `GluingStatements.lean`, `CubeStatements.lean`: the statements of the steps, as
  propositions `..._st`. `MainFromSteps.lean` derives the theorems from them, and `MainTheorems.lean` puts in the
  proofs `..._pf`.
- `ThreeVertices/GraphInduction.lean`, `GluingTheorem.lean`, `SmallPieces.lean`, `ThreeInnerVertices.lean`: steps 21,
  10 and 18.
- `ThreeVertices/Graphs/`: tables of graphs, gluing at the terminals, small graphs (step 1).
- `ThreeVertices/NormalForm/`: step 3. `Path/`: step 4. `TwoVector/`: steps 5 and 6, the frame of step 7 and the Gram
  determinants of step 10. `Merge/`: steps 7 to 9.
- `ThreeVertices/Hubs/`: steps 11 and 13, the strict tables `S1`, `S2`, `D` of step 18, and symmetries of `Phi`.
  `Cube/`: steps 14 to 17. `Correlation/`: steps 12, 19 and 20.
- `Criterion/`: the polynomial `Phi`, its 64 coefficients and the matrix criterion (step 2). It does not use graphs.

From the package of the 76/75 bound the proof uses `ForestCorrelations/`, the Lean library of Kortchemski et al.,
ported to Lean v4.36.0 (see [PORT.md](../../forest-edge-bound-76-75/lean/PORT.md)), which provides the definitions,
the decomposition of a graph into components at a set of vertices and the Rayleigh property; and parts of `Full/` and
`USF/`, for the partition of the terminals induced by a forest. The 76/75 bound itself is not used, and its
certificate is not compiled.

The Lean proof was written by agents running Anthropic's Claude Opus 5.6, with two exceptions in `Criterion/`: the
definitions and determinant identities (`Defs`, `Determinant`, `Minors`) were written by Claude Opus 5.5, and
`Sylvester` by Google's Gemini 4 Neon.
