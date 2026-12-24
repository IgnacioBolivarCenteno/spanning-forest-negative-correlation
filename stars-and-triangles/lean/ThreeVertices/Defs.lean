import Criterion.MatrixCriterion
import Full.Inputs
import ForestCorrelations.Edge.Disjoint
import ForestCorrelations.Kernel.Choices
import ForestCorrelations.Kernel.Diagonal
import ForestCorrelations.Terminal.ComponentAdditivity

/-!
# Shared definitions

Tables: `KGW.Table ℝ = Fin 15 → ℝ`, index order 0 = 0123, 1 = 012, 2 = 013, 3 = 01/23, 4 = 01, 5 = 023,
6 = 02/13, 7 = 02, 8 = 03/12, 9 = 123, 10 = 12, 11 = 03, 12 = 13, 13 = 23, 14 = all separate.
From the library `Criterion` (namespace `KGW.PS`): `Ph` (the quintic Phi, a polynomial, no division),
`edAll w01 w02 w03 w12 w13 w23 T` (terminal edges added), `Fw T w.. = Ph (edAll w.. T)`, `NN F` (`F ≥ 0` on the orthant),
`Nn T` (entries `≥ 0`, entry 14 `> 0`). `KGW.tmul` is the product of tables.

Numbers of statements and equations and the words "the paper", here, in the other files of `ThreeVertices/` and in `Criterion/`,
refer to the paper on components with at most three vertices (doi:10.5281/zenodo.25544843), and "`README.md`" there means the
outline in the README of its Lean package.
-/

open KGW KGW.PS ForestCorrelations Finset
open scoped Classical

namespace Three

abbrev Tab := KGW.Table ℝ

/-- Good table (Definition 2.3, in the form of Lemma 2.4(a)). -/
def Good (T : Tab) : Prop := 0 < T 14 ∧ NN (Fw T)

/-- Terminal edges added, weights in the order 01, 02, 03, 12, 13, 23. -/
def ad (v : Fin 6 → ℝ) (T : Tab) : Tab := edAll (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) T

/-- The unit table (no edges). -/
def one : Tab := fun k => if k = 14 then 1 else 0

/-! ## Tables of networks -/

section Graph
universe u v
variable {V : Type u} {E : Type v}

/-- Table of the graph with label set `L` and terminals `t 0, ..., t 3`.
The pairs in `Full.bitsF` are numbered `01, 23, 02, 03, 12, 13`. -/
noncomputable def tabOn (G : Network V E) (w : E → ℝ) (L : Finset E) (t : Fin 4 → V) : Tab :=
  let m (S : Finset (Fin 6)) : ℝ := massOn G w L (fun F => Full.bitsF G t F = S)
  ![m {0,1,2,3,4,5}, m {0,2,4}, m {0,3,5}, m {0,1}, m {0}, m {1,2,3}, m {2,5}, m {2}, m {3,4},
    m {1,4,5}, m {4}, m {3}, m {5}, m {1}, m ∅]

end Graph

/-! ## Computable tables of small graphs -/

/-- Index of the partition with the given connected pairs `01, 02, 03, 12, 13, 23`. -/
def pat (b01 b02 b03 b12 b13 b23 : Bool) : Fin 15 :=
  if b01 then (if b02 then (if b03 then 0 else 1) else if b03 then 2 else if b23 then 3 else 4)
  else if b02 then (if b03 then 5 else if b13 then 6 else 7)
  else if b03 then (if b12 then 8 else 11)
  else if b12 then (if b13 then 9 else 10)
  else if b13 then 12 else if b23 then 13 else 14

section Run
variable {U L : Type*} [DecidableEq L]

/-- Partition of the terminals `t` induced by a labelling `l` of the vertices. -/
def patl (t : Fin 4 → U) (l : U → L) : Fin 15 :=
  pat (l (t 0) = l (t 1)) (l (t 0) = l (t 2)) (l (t 0) = l (t 3)) (l (t 1) = l (t 2))
    (l (t 1) = l (t 3)) (l (t 2) = l (t 3))

/-- Unite the classes of `x` and `y`. -/
def mergeL (l : U → L) (x y : U) : U → L := fun z => if l z = l y then l x else l z

/-- Sum over the forests of a list of weighted edges, starting from the classes of `l`. -/
def run (t : Fin 4 → U) : List (U × U × ℝ) → (U → L) → Tab
  | [], l => fun k => if patl t l = k then 1 else 0
  | (x, y, c) :: es, l => fun k =>
      run t es l k + (if l x = l y then 0 else c * run t es (mergeL l x y) k)

end Run

/-- Edges of the graph with terminals `0..3` and inner vertices `4, 5, 6`: `s i a` joins inner vertex
`4 + i` to terminal `a`; `r k` joins the two inner vertices other than `4 + k`. -/
def PTedges (s : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ) : List (Fin 7 × Fin 7 × ℝ) :=
  [(4, 5, r 2), (4, 6, r 1), (5, 6, r 0), (3, 4, s 0 3), (3, 5, s 1 3), (3, 6, s 2 3),
   (2, 4, s 0 2), (2, 5, s 1 2), (2, 6, s 2 2), (1, 4, s 0 1), (1, 5, s 1 1), (1, 6, s 2 1),
   (0, 4, s 0 0), (0, 5, s 1 0), (0, 6, s 2 0)]

/-- Table of that graph (no terminal-terminal edges). -/
def PT (s : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ) : Tab := run ![0, 1, 2, 3] (PTedges s r) (id : Fin 7 → Fin 7)

def NnG (s : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ) : Prop := (∀ i a, 0 ≤ s i a) ∧ ∀ k, 0 ≤ r k

/-- The operator `E` of Section 6: forget terminal 0 and put it back isolated. -/
def iso0 (T : Tab) : Tab :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, T 0 + T 9, T 1 + T 8 + T 10, 0, T 2 + T 6 + T 12, T 3 + T 5 + T 13,
    T 4 + T 7 + T 11 + T 14]

/-- One labelling for each of the 15 partitions. -/
def rep : Fin 15 → Fin 4 → Fin 4 :=
  ![![0,0,0,0], ![0,0,0,3], ![0,0,2,0], ![0,0,2,2], ![0,0,2,3], ![0,1,0,0], ![0,1,0,1], ![0,1,0,3],
    ![0,1,1,0], ![0,1,1,1], ![0,1,1,3], ![0,1,2,0], ![0,1,2,1], ![0,1,2,2], ![0,1,2,3]]

/-- Vertices `0..3` terminals, `4, 5` hubs. `β` is a table with the terminals `4, 5, 2, 3`; new terminals
0 and 1 are joined to the hubs with weights `a`, `b`, and the hubs are forgotten. -/
def TH (β : Tab) (a b : Fin 2 → ℝ) : Tab := fun k => ∑ p : Fin 15, β p *
  run ![0, 1, 2, 3] [(0, 4, a 0), (0, 5, a 1), (1, 4, b 0), (1, 5, b 1)]
    (![4, 5, (rep p 2).castLE (by omega), (rep p 3).castLE (by omega), (rep p 0).castLE (by omega),
      (rep p 1).castLE (by omega)] : Fin 6 → Fin 6) k

/-! ## Cube coordinates (Section 7) -/

/-- Terminals 0 and 1 joined to the hub `i` with weights `U i * x i` and `U i * (1 - x i)`;
background spokes `s2` (terminal 2), `s3` (terminal 3), inner edges `r`. -/
def CT (U s2 s3 r : Fin 3 → ℝ) (x : Fin 3 → ℝ) : Tab :=
  PT (fun i => ![U i * x i, U i * (1 - x i), s2 i, s3 i]) r

/-- The point `q_i = -e_i / U_i`. -/
noncomputable def qpt (U : Fin 3 → ℝ) (i : Fin 3) : Fin 3 → ℝ := fun j => if j = i then -1 / U i else 0

/-- Exactly one coordinate is 0 or 1, the other two are strictly between. -/
def OpenFace (x : Fin 3 → ℝ) : Prop := ∃ i, (x i = 0 ∨ x i = 1) ∧ ∀ j, j ≠ i → 0 < x j ∧ x j < 1

/-! ## Normal form data at the pivot 0 (Section 3), for tables with entry 14 equal to 1 -/

abbrev M3 := Matrix (Fin 3) (Fin 3) ℝ
def cof (M : M3) : M3 := M.adjugate.transpose
def ip (X Y : M3) : ℝ := (X.transpose * Y).trace
structure Dat where
  a : ℝ
  A : M3
  B : M3
  D : M3
  Y : M3

/-- Reduced table: the edges `a_ij` divided out (equation (3.1)). Entries 9, 5, 2, 1 are `t_0..t_3`,
entries 3, 6, 8 are `f_1, f_2, f_3`, entry 0 is `W'`. -/
def red (T : Tab) : Tab := edAll (-T 4) (-T 7) (-T 11) (-T 10) (-T 12) (-T 13) T

/-- Equation (3.2). -/
noncomputable def dat (T : Tab) : Dat :=
  let R := red T
  let t0 := R 9; let t1 := R 5; let t2 := R 2; let t3 := R 1
  let f1 := R 3; let f2 := R 6; let f3 := R 8
  let o := (R 0 - f1 - f2 - f3) / 2
  { a := o - t0
    A := !![T 13 - t0 - t1 - f2 - f3, -t0 - f3, -t0 - f2;
            -t0 - f3, T 12 - t0 - t2 - f1 - f3, -t0 - f1;
            -t0 - f2, -t0 - f1, T 10 - t0 - t3 - f1 - f2]
    B := !![T 4 - t2 - t3 - f2 - f3, t3 + f3, t2 + f2;
            t3 + f3, T 7 - t1 - t3 - f1 - f3, t1 + f1;
            t2 + f2, t1 + f1, T 11 - t1 - t2 - f1 - f2]
    D := !![o - t1, o + f2, o + f3; o + f1, o - t2, o + f3; o + f1, o + f2, o - t3]
    Y := -Matrix.diagonal ![o + f1, o + f2, o + f3] }

namespace Dat
def add (d e : Dat) : Dat := ⟨d.a + e.a, d.A + e.A, d.B + e.B, d.D + e.D, d.Y + e.Y⟩
end Dat

end Three
