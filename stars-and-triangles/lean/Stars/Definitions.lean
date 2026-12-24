import ThreeVertices.Statements

/-!
# Definitions for the star theorem

Tables are those of `ThreeVertices`: `Table K = Fin 15 → K`, index order
0 = 0123, 1 = 012, 2 = 013, 3 = 01/23, 4 = 01, 5 = 023, 6 = 02/13, 7 = 02, 8 = 03/12, 9 = 123, 10 = 12, 11 = 03,
12 = 13, 13 = 23, 14 = all separate. The two edges are e = 01 and f = 23. The four crossing pairs are always taken in
the order 02, 03, 12, 13; a 2 x 2 matrix with rows 0, 1 and columns 2, 3 is a function `Fin 4 → K` in this order.

The algebraic definitions are over any field; the theorems are over the real numbers.
-/

open KGW Finset

namespace Stars

section Algebra
variable {K : Type*} [Field K]

/-- Determinant of a 2 x 2 matrix. -/
def det4 (z : Fin 4 → K) : K := z 0 * z 3 - z 1 * z 2

/-- Entries of a table at the crossing pairs. -/
def cr (T : Table K) : Fin 4 → K := ![T 7, T 11, T 10, T 12]

/-- `N_e N_f - Z N_ef` of the table `T` after a real number `E i` of parallel edges has been put on each crossing pair:
one edge is `1 + x`, `E` of them are `exp (E x)` with `x = t + t' - t t'` in the product of two copies.
`QE 0 T` is the gap of `T`. -/
def QE (E : Fin 4 → K) (T : Table K) : K :=
  (T 14 * det4 E) ^ 2
    + 2 * T 14 * det4 E * (E 0 * T 12 - E 1 * T 10 - E 2 * T 11 + E 3 * T 7)
    + E 0 * E 0 * (T 4 * T 11 + T 4 * T 12 + T 4 * T 13 + T 10 * T 11 + T 10 * T 12 + T 10 * T 13 + T 11 * T 12 + T
        12 * T 12 + T 12 * T 13 + T 12 * T 14 - T 2 * T 14 - T 3 * T 14 - T 8 * T 14 - T 9 * T 14)
    + E 0 * E 1 * (2 * T 4 * T 13 + 2 * T 10 * T 13 + 2 * T 12 * T 13 - 2 * T 3 * T 14 - 2 * T 9 * T 14)
    + E 0 * E 2 * (2 * T 4 * T 11 + 2 * T 4 * T 12 + 2 * T 4 * T 13 - 2 * T 2 * T 14 - 2 * T 3 * T 14)
    + E 0 * E 3 * (2 * T 4 * T 13 + 2 * T 6 * T 14 + 2 * T 7 * T 12 - 2 * T 3 * T 14 - 2 * T 10 * T 11)
    + E 0 * (T 1 * T 11 + T 1 * T 12 + T 1 * T 13 + T 2 * T 13 + T 4 * T 5 + T 4 * T 6 + T 4 * T 8 + T 4 * T 9 + T 4
        * T 13 + T 5 * T 10 + T 5 * T 12 + T 6 * T 10 + T 6 * T 11 + 2 * T 6 * T 12 + T 6 * T 13 + T 6 * T 14 + T 7 *
        T 12 + T 8 * T 12 + T 8 * T 13 + T 8 * T 14 - T 0 * T 14 - T 2 * T 7 - T 2 * T 10 - T 3 * T 7 - T 3 * T 10 -
        T 3 * T 11 - T 3 * T 12 - T 3 * T 14 - T 7 * T 8 - T 7 * T 9 - T 9 * T 11 - T 10 * T 11)
    + E 1 * E 1 * (T 4 * T 7 + T 4 * T 10 + T 4 * T 13 + T 7 * T 10 + T 7 * T 12 + T 10 * T 10 + T 10 * T 12 + T 10 *
        T 13 + T 10 * T 14 + T 12 * T 13 - T 1 * T 14 - T 3 * T 14 - T 6 * T 14 - T 9 * T 14)
    + E 1 * E 2 * (2 * T 4 * T 13 + 2 * T 8 * T 14 + 2 * T 10 * T 11 - 2 * T 3 * T 14 - 2 * T 7 * T 12)
    + E 1 * E 3 * (2 * T 4 * T 7 + 2 * T 4 * T 10 + 2 * T 4 * T 13 - 2 * T 1 * T 14 - 2 * T 3 * T 14)
    + E 1 * (T 1 * T 13 + T 2 * T 7 + T 2 * T 10 + T 2 * T 13 + T 4 * T 5 + T 4 * T 6 + T 4 * T 8 + T 4 * T 9 + T 4 *
        T 13 + T 5 * T 10 + T 5 * T 12 + T 6 * T 10 + T 6 * T 13 + T 6 * T 14 + T 7 * T 8 + 2 * T 8 * T 10 + T 8 * T
        12 + T 8 * T 13 + T 8 * T 14 + T 10 * T 11 - T 0 * T 14 - T 1 * T 11 - T 1 * T 12 - T 3 * T 7 - T 3 * T 10 -
        T 3 * T 11 - T 3 * T 12 - T 3 * T 14 - T 6 * T 11 - T 7 * T 9 - T 7 * T 12 - T 9 * T 11)
    + E 2 * E 2 * (T 4 * T 11 + T 4 * T 12 + T 4 * T 13 + T 7 * T 11 + T 7 * T 12 + T 7 * T 13 + T 11 * T 11 + T 11 *
        T 12 + T 11 * T 13 + T 11 * T 14 - T 2 * T 14 - T 3 * T 14 - T 5 * T 14 - T 6 * T 14)
    + E 2 * E 3 * (2 * T 4 * T 13 + 2 * T 7 * T 13 + 2 * T 11 * T 13 - 2 * T 3 * T 14 - 2 * T 5 * T 14)
    + E 2 * (T 1 * T 11 + T 1 * T 12 + T 1 * T 13 + T 2 * T 13 + T 4 * T 5 + T 4 * T 6 + T 4 * T 8 + T 4 * T 9 + T 4
        * T 13 + T 6 * T 11 + T 6 * T 13 + T 6 * T 14 + T 7 * T 8 + T 7 * T 9 + 2 * T 8 * T 11 + T 8 * T 12 + T 8 * T
        13 + T 8 * T 14 + T 9 * T 11 + T 10 * T 11 - T 0 * T 14 - T 2 * T 7 - T 2 * T 10 - T 3 * T 7 - T 3 * T 10 - T
        3 * T 11 - T 3 * T 12 - T 3 * T 14 - T 5 * T 10 - T 5 * T 12 - T 6 * T 10 - T 7 * T 12)
    + E 3 * E 3 * (T 4 * T 7 + T 4 * T 10 + T 4 * T 13 + T 7 * T 7 + T 7 * T 10 + T 7 * T 11 + T 7 * T 13 + T 7 * T
        14 + T 10 * T 11 + T 11 * T 13 - T 1 * T 14 - T 3 * T 14 - T 5 * T 14 - T 8 * T 14)
    + E 3 * (T 1 * T 13 + T 2 * T 7 + T 2 * T 10 + T 2 * T 13 + T 4 * T 5 + T 4 * T 6 + T 4 * T 8 + T 4 * T 9 + T 4 *
        T 13 + 2 * T 6 * T 7 + T 6 * T 10 + T 6 * T 11 + T 6 * T 13 + T 6 * T 14 + T 7 * T 8 + T 7 * T 9 + T 7 * T 12
        + T 8 * T 13 + T 8 * T 14 + T 9 * T 11 - T 0 * T 14 - T 1 * T 11 - T 1 * T 12 - T 3 * T 7 - T 3 * T 10 - T 3
        * T 11 - T 3 * T 12 - T 3 * T 14 - T 5 * T 10 - T 5 * T 12 - T 8 * T 12 - T 10 * T 11)
    + (T 1 * T 5 + T 1 * T 6 + T 1 * T 8 + T 1 * T 9 + T 1 * T 13 + T 2 * T 5 + T 2 * T 6 + T 2 * T 8 + T 2 * T 9 + T
        2 * T 13 + T 4 * T 5 + T 4 * T 6 + T 4 * T 8 + T 4 * T 9 + T 4 * T 13 + T 5 * T 6 + T 5 * T 8 + T 6 * T 6 + T
        6 * T 7 + 2 * T 6 * T 8 + T 6 * T 9 + T 6 * T 10 + T 6 * T 11 + T 6 * T 12 + T 6 * T 13 + T 6 * T 14 + T 7 *
        T 8 + T 8 * T 8 + T 8 * T 9 + T 8 * T 10 + T 8 * T 11 + T 8 * T 12 + T 8 * T 13 + T 8 * T 14 - T 0 * T 7 - T
        0 * T 10 - T 0 * T 11 - T 0 * T 12 - T 0 * T 14 - T 3 * T 7 - T 3 * T 10 - T 3 * T 11 - T 3 * T 12 - T 3 * T
        14)

/-- Weight of `02|13` minus weight of `03|12`, both without the part that comes from pairs, for `T 14 = 1`. -/
def sg (T : Table K) : K := (T 6 * T 14 - T 7 * T 12 - (T 8 * T 14 - T 11 * T 10)) / T 14 ^ 2

/-- A quadratic function of a symmetric 4 x 4 matrix; for `V i j = v i * v j` it is `det4 v ^ 2`. -/
def sdet (V : Fin 4 → Fin 4 → K) : K :=
  V 0 0 * V 3 3 + V 1 1 * V 2 2 - 2 * (V 0 1 * V 2 3 + V 0 2 * V 1 3 - V 0 3 * V 1 2)

/-- `sdet` at `w wᵀ + L`. -/
def sd (w : Fin 4 → K) (L : Fin 4 → Fin 4 → K) : K := sdet fun i j => w i * w j + L i j

/-! ## The tables of stars -/

/-- Sum of the four entries. -/
def tot (p : Fin 4 → K) : K := p 0 + p 1 + p 2 + p 3

/-- Table of one inner vertex, joined to the terminals with weights `p`. -/
def Lam (p : Fin 4 → K) : Table K :=
  ![p 0 * p 1 * p 2 * p 3, p 0 * p 1 * p 2, p 0 * p 1 * p 3, 0, p 0 * p 1, p 0 * p 2 * p 3, 0, p 0 * p 2, 0,
    p 1 * p 2 * p 3, p 1 * p 2, p 0 * p 3, p 1 * p 3, p 2 * p 3, 1 + tot p]

/-- Table of a star with hub spokes `q`; a leaf is `(p, w)`: spokes `p`, weight `w` of the edge to the hub.
Either the edge to the hub is absent, or it is contracted. -/
def starT : List ((Fin 4 → K) × K) → (Fin 4 → K) → Table K
  | [], q => Lam q
  | (p, w) :: l, q => tmul (Lam p) (starT l q) + w • starT l (q + p)

/-! ## The star formula -/

/-- One step for one leaf: `leaf p u`, where the leaf joins the hub with probability `u`, or `top p`, the coefficient of
`-u (1 - u)` in it. -/
inductive Op (K : Type*) where
  | leaf (p : Fin 4 → K) (u : K)
  | top (p : Fin 4 → K)

/-- Left side: tables. -/
def tabOp : List (Op K) → (Fin 4 → K) → Table K
  | [], q => Lam q
  | .leaf p u :: l, q => ((1 - u) / (1 + tot p)) • tmul (Lam p) (tabOp l q) + u • tabOp l (q + p)
  | .top p :: l, q => tabOp l (q + p) - (1 / (1 + tot p)) • tmul (Lam p) (tabOp l q)

/-- State on the right side. `N` = bundles plus the leaves that did not join, `H` = weight of the hub, `h` = marks at the hub,
`B` = sum of `n nᵀ` with weights. -/
structure St (K : Type*) where
  N : Fin 4 → K
  H : K
  h : Fin 4 → K
  B : Fin 4 → Fin 4 → K

/-- Crossing part of `n nᵀ`. -/
def cross (n : Fin 4 → K) : Fin 4 → K := ![n 0 * n 2, n 0 * n 3, n 1 * n 2, n 1 * n 3]

/-- A leaf with spokes `p`, marks `n` and probability `u` changes the state by adding numbers. -/
def St.shift (s : St K) (p : Fin 4 → K) (u : K) (n : Fin 4 → K) : St K where
  N := fun i => s.N i + (1 - u) / (1 + tot p) * cross n i
  H := s.H + u * tot p
  h := fun i => s.h i + u * n i
  B := fun i j => s.B i j + u * (1 - u) / (1 + tot p) * (n i * n j)

/-- `H² D² + 2 H D ⟨cof N, Y⟩ + 2 D det Y + tr (A cof N C (cof N)ᵀ)` with `D = det N`, `Om = [[A, Y], [Yᵀ, C]]`. -/
def Psi0 (N : Fin 4 → K) (H : K) (Om : Fin 4 → Fin 4 → K) : K :=
  let D := det4 N
  let M : Fin 2 → Fin 2 → K := ![![N 3, -N 2], ![-N 1, N 0]]
  let A : Fin 2 → Fin 2 → K := ![![Om 0 0, Om 0 1], ![Om 1 0, Om 1 1]]
  let C : Fin 2 → Fin 2 → K := ![![Om 2 2, Om 2 3], ![Om 3 2, Om 3 3]]
  H ^ 2 * D ^ 2 + 2 * H * D * (N 3 * Om 0 2 - N 2 * Om 0 3 - N 1 * Om 1 2 + N 0 * Om 1 3)
    + 2 * D * (Om 0 2 * Om 1 3 - Om 0 3 * Om 1 2)
    + ∑ a, ∑ b, ∑ c, ∑ d, A a b * M b c * C c d * M a d

def Psi (s : St K) : K := Psi0 s.N s.H fun i j => s.h i * s.h j + s.B i j

/-- Mean over a number that is 0 or `1 + p`, with mean `p`: then the second moment is `p² + p`. -/
def mean1 (p : K) (f : K → K) : K := (f 0 + p * f (1 + p)) / (1 + p)

/-- Mean over four independent marks. -/
def mean (p : Fin 4 → K) (f : (Fin 4 → K) → K) : K :=
  mean1 (p 0) fun a => mean1 (p 1) fun b => mean1 (p 2) fun c => mean1 (p 3) fun d => f ![a, b, c, d]

/-- Right side: means over the marks of the leaves. For `top` the second difference in `u`, which is the coefficient of `u²`. -/
def valOp : List (Op K) → (St K → K) → St K → K
  | [], F, s => F s
  | .leaf p u :: l, F, s => mean p fun n => valOp l F (s.shift p u n)
  | .top p :: l, F, s => mean p fun n =>
      (valOp l F (s.shift p 2 n) - 2 * valOp l F (s.shift p 1 n) + valOp l F (s.shift p 0 n)) / 2

/-- The state of a hub with weight `1 + tot q` and marks `n`, without leaves. -/
def hub (E q n : Fin 4 → K) : St K := ⟨E, 1 + tot q, n, fun _ _ => 0⟩

/-- Right side of the star formula. -/
def rhs (l : List (Op K)) (E q : Fin 4 → K) : K := mean q fun n => valOp l Psi (hub E q n)

end Algebra

/-! ## Certified tables -/

/-- `T` has a certificate: a finite probability space `q`, random 2 x 2 matrices `R` and random positive semidefinite 4 x 4
matrices `L` with the right means, such that the gap with any real bundles `E` is at least the mean of `sd (E + R) L`.
As `sd` is nonnegative at positive semidefinite matrices, the gap is nonnegative. -/
structure Cert (T : Table ℝ) : Prop where
  pos : 0 < T 14
  ex : ∃ (ι : Type) (_ : Fintype ι) (q : ι → ℝ) (R : ι → Fin 4 → ℝ) (L : ι → Matrix (Fin 4) (Fin 4) ℝ),
    (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧ (∀ i, (L i).PosSemidef) ∧
    (∀ a, ∑ i, q i * R i a = cr T a / T 14) ∧
    ∑ i, q i * det4 (R i) = det4 (cr T) / T 14 ^ 2 ∧
    ∑ i, q i * (L i 0 3 - L i 1 2) = -sg T ∧
    ∀ E : Fin 4 → ℝ, T 14 ^ 2 * ∑ i, q i * sd (E + R i) (L i) ≤ QE E T

end Stars
