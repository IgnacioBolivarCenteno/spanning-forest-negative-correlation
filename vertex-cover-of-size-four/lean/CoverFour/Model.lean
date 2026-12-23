import ThreeVertices.Defs

/-!
# The small model: star operators, forest sums and the explicit form of the kernel `K`

Terminals: `0 = c`, `1, 2, 3 = z₁, z₂, z₃` (the vertex cover) and `4 = g`, the ghost. The vertex `d` is joined to
`z₁, z₂, z₃` with weights `y`. Every other vertex is an outside vertex, given by a vector `x : Fin 5 → R`: the weights of its
edges to `c, z₁, z₂, z₃` and, in place 4, its mass. A labelling `l : Fin 5 → Fin 5` stands for a partition of the terminals.
Everything is over a commutative ring, so that the definitions can be evaluated over `ℤ`.
-/

open Finset

namespace CoverFour

abbrev Lb := Fin 5 → Fin 5
/-- The terminal `z_{j+1}`. -/
def zz (j : Fin 3) : Fin 5 := j.succ.castSucc

/-- The elements of `S` lie in different blocks. -/
def Trv (l : Lb) (S : Finset (Fin 5)) : Prop := ∀ i ∈ S, ∀ j ∈ S, l i = l j → i = j
instance (l : Lb) (S : Finset (Fin 5)) : Decidable (Trv l S) := by unfold Trv; infer_instance

/-- Unite the blocks that meet `S`. -/
def joinS (l : Lb) (S : Finset (Fin 5)) : Lb := fun z =>
  if ∃ i ∈ S, l i = l z then (S.image l).fold min 4 id else l z

section
variable {R : Type*} [CommRing R]

/-- One outside vertex with weights `x`: the sum over the sets of blocks to which it is joined. -/
def att (x : Fin 5 → R) (F : Lb → R) (l : Lb) : R :=
  ∑ S : Finset (Fin 5), if Trv l S then (∏ i ∈ S, x i) * F (joinS l S) else 0

/-- One edge of weight `q` between the terminals `i` and `j`. -/
def edg (i j : Fin 5) (q : R) (F : Lb → R) (l : Lb) : R :=
  F l + if l i = l j then 0 else q * F (joinS l {i, j})

/-- Sum over the forests on the outside vertices `X`, evaluated by `F` on the partition of the terminals. -/
def val (X : List (Fin 5 → R)) (F : Lb → R) : R := X.foldr att F id

/-- The same with further edges `es` between terminals. -/
def valE (es : List (Fin 5 × Fin 5 × R)) (X : List (Fin 5 → R)) (F : Lb → R) : R :=
  es.foldr (fun e => edg e.1 e.2.1 e.2.2) (X.foldr att F) id

/-- Partition of `{c, d, g}` when `d` is joined to the blocks of `z_j`, `j ∈ S`:
0 all separate, 1 `cd|g`, 2 `cg|d`, 3 `dg|c`, 4 `cdg`. -/
def kind (l : Lb) (S : Finset (Fin 3)) : Fin 5 :=
  if l 0 = l 4 then (if ∃ j ∈ S, l (zz j) = l 0 then 4 else 2)
  else if ∃ j ∈ S, l (zz j) = l 0 then (if ∃ j ∈ S, l (zz j) = l 4 then 4 else 1)
  else if ∃ j ∈ S, l (zz j) = l 4 then 3 else 0

/-- The star of `d` added. -/
def cl (y : Fin 3 → R) (k : Fin 5) (l : Lb) : R :=
  ∑ S : Finset (Fin 3), if (∀ i ∈ S, ∀ j ∈ S, l (zz i) = l (zz j) → i = j) ∧ kind l S = k then ∏ j ∈ S, y j else 0

/-- The quadratic form `R = P₁(P₀ + P₁ + P₂ + P₃) + P₂P₃ - P₀P₄` of the five partition sums. -/
def Rf (p : Fin 5 → R) : R := p 1 * (p 0 + p 1 + p 2 + p 3) + p 2 * p 3 - p 0 * p 4
/-- The sum of all five. -/
def Zf (p : Fin 5 → R) : R := p 0 + p 1 + p 2 + p 3 + p 4

/-- The mass removed. -/
def nog (x : Fin 5 → R) : Fin 5 → R := Function.update x 4 0

/-! ## The kernel `K` -/

/-- Blocks off the path (labels outside `O`, not the block of the ghost) may hang on the path. -/
def off (O : Finset (Fin 5)) (v : Fin 3 → R) (l : Lb) : R :=
  if l 4 ∈ O then 0 else ∏ b ∈ univ \ insert (l 4) O, (1 + ∑ k : Fin 3, if l (zz k) = b then v k else 0)

/-- Path amplitude without special vertices; the last cover vertex is `z_{j+1}` and the factor `y j` is left out. -/
def am0 (y : Fin 3 → R) (j : Fin 3) (l : Lb) : R := if l 0 = l (zz j) then off {l 0} y l else 0

/-- One special vertex, traversed from terminal `a` to terminal `b`; `v` = weights at `d` and at the special vertex. -/
def dir1 (v : Fin 3 → R) (j : Fin 3) (a b : Fin 4) (l : Lb) : R :=
  if l 0 = l a.castSucc ∧ l b.castSucc = l (zz j) ∧ l a.castSucc ≠ l b.castSucc then
    off {l a.castSucc, l b.castSucc} v l else 0

/-- Two special vertices, traversed in the order `a → b`, `a' → b'`. -/
def dir2 (v : Fin 3 → R) (j : Fin 3) (a b a' b' : Fin 4) (l : Lb) : R :=
  if l 0 = l a.castSucc ∧ l b.castSucc = l a'.castSucc ∧ l b'.castSucc = l (zz j) ∧
      l a.castSucc ≠ l b.castSucc ∧ l a'.castSucc ≠ l b'.castSucc ∧ l a.castSucc ≠ l b'.castSucc then
    off {l a.castSucc, l b.castSucc, l b'.castSucc} v l else 0

/-- Three special vertices; every terminal is on the path. -/
def dir3 (j : Fin 3) (a b a' b' a'' b'' : Fin 4) : R :=
  if a = 0 ∧ b = a' ∧ b' = a'' ∧ b'' = j.succ ∧ [0, b, b', b''].Nodup then 1 else 0

/-- Signed amplitudes: `-1` for each reversed direction, sign of the order. -/
def am1 (v : Fin 3 → R) (j : Fin 3) (a b : Fin 4) (l : Lb) : R := dir1 v j a b l - dir1 v j b a l
def am2 (v : Fin 3 → R) (j : Fin 3) (a b a' b' : Fin 4) (l : Lb) : R :=
  (dir2 v j a b a' b' l - dir2 v j b a a' b' l - dir2 v j a b b' a' l + dir2 v j b a b' a' l)
  - (dir2 v j a' b' a b l - dir2 v j b' a' a b l - dir2 v j a' b' b a l + dir2 v j b' a' b a l)
/-- Three special vertices, traversed in the order `p, q, r`; the signs of the directions only. -/
def or3 (j : Fin 3) (p q r : Fin 4 × Fin 4) : R :=
  dir3 j p.1 p.2 q.1 q.2 r.1 r.2 - dir3 j p.2 p.1 q.1 q.2 r.1 r.2 - dir3 j p.1 p.2 q.2 q.1 r.1 r.2
  - dir3 j p.1 p.2 q.1 q.2 r.2 r.1 + dir3 j p.2 p.1 q.2 q.1 r.1 r.2 + dir3 j p.2 p.1 q.1 q.2 r.2 r.1
  + dir3 j p.1 p.2 q.2 q.1 r.2 r.1 - dir3 j p.2 p.1 q.2 q.1 r.2 r.1

/-- Edge sets at a special vertex `u`: one edge `iu` (`inl i`), or both edges `iu, uj` (`inr (i, j)`, `i < j`). -/
abbrev Ix := Fin 4 ⊕ (Fin 4 × Fin 4)
/-- Weight of the edge set. -/
def co (x : Fin 4 → R) : Ix → R
  | .inl i => x i
  | .inr (i, j) => if i < j then x i * x j else 0
/-- Sum over the other end of the path at `u`. -/
def lin (x : Fin 4 → R) (s : Ix) (f : Fin 4 → Fin 4 → R) : R :=
  match s with
  | .inl i => ∑ j, x j * f i j
  | .inr (i, j) => f i j

/-- The two edge sets meet at one of `z₁, z₂, z₃`, so they lie in one component of the edge set. -/
def mrg (s t : Ix) : Bool :=
  let e : Ix → Finset (Fin 4) := fun s => match s with | .inl i => {i} | .inr (i, j) => {i, j}
  decide (∃ i : Fin 4, i ≠ 0 ∧ i ∈ e s ∧ i ∈ e t)
/-- `-1` if `v` is visited before `u`. -/
def inv (ρ : Equiv.Perm (Fin 3)) (u v : Fin 3) : ℤ := if ρ.symm v < ρ.symm u then -1 else 1
/-- Sign of the order `ρ` of the components of the edge set: the sign of `ρ`, corrected when components merge. -/
def sg3 (s : Fin 3 → Ix) (ρ : Equiv.Perm (Fin 3)) : ℤ :=
  inv ρ 0 1 * inv ρ 0 2 * inv ρ 1 2 *
    if mrg (s 0) (s 1) || mrg (s 0) (s 2) || mrg (s 1) (s 2) then
      if !mrg (s 0) (s 1) then inv ρ 0 1 else if !mrg (s 0) (s 2) then inv ρ 0 2
      else if !mrg (s 1) (s 2) then inv ρ 1 2 else 1
    else 1
/-- Signed amplitude with three special vertices; the vertex `u` joins `(L u).1` and `(L u).2`. -/
def am3 (s : Fin 3 → Ix) (j : Fin 3) (L : Fin 3 → Fin 4 × Fin 4) : R :=
  ∑ ρ : Equiv.Perm (Fin 3), (sg3 s ρ : R) * or3 j (L (ρ 0)) (L (ρ 1)) (L (ρ 2))

/-- With the last edge `z_j d` in the edge set or not. -/
def Gy (y a b : Fin 3 → R) : R := (∑ j, y j * a j) * (∑ j, y j * b j) + ∑ j, y j * (a j * b j)

def xz (x : Fin 4 → R) : Fin 3 → R := fun k => x k.succ

/-- The part with three special vertices, first piece: squares of determinants, without the six edge sets that are
matchings between the special vertices and `z₁, z₂, z₃`. -/
def isMatch (s : Fin 3 → Ix) : Bool :=
  match s 0, s 1, s 2 with
  | .inl i, .inl j, .inl k => i ≠ 0 && j ≠ 0 && k ≠ 0 && i ≠ j && i ≠ k && j ≠ k
  | _, _, _ => false
def amp3 (x : Fin 3 → Fin 4 → R) (s : Fin 3 → Ix) (j : Fin 3) : R :=
  lin (x 0) (s 0) fun a b => lin (x 1) (s 1) fun a' b' => lin (x 2) (s 2) fun a'' b'' => am3 s j ![(a, b), (a', b'), (a'', b'')]
def E3det (x : Fin 3 → Fin 4 → R) (y : Fin 3 → R) : R :=
  ∑ s0 : Ix, ∑ s1 : Ix, ∑ s2 : Ix, co (x 0) s0 * co (x 1) s1 * co (x 2) s2 *
    ((if isMatch ![s0, s1, s2] then 0 else (∑ j, y j * amp3 x ![s0, s1, s2] j) ^ 2)
      + ∑ j, y j * amp3 x ![s0, s1, s2] j ^ 2)

/-- Second piece: the six matchings `u ↦ z_{σ u}`; a path visits the special vertices in the order `ρ`. -/
def ordw (x : Fin 3 → Fin 4 → R) (y : Fin 3 → R) (σ ρ : Equiv.Perm (Fin 3)) : R :=
  x (ρ 0) 0 * x (ρ 1) (σ (ρ 0)).succ * x (ρ 2) (σ (ρ 1)).succ * y (σ (ρ 2))
/-- Sign of a pair of orders: `+1` for equal or opposite orders, `-1` otherwise. -/
def eps (ρ ρ' : Equiv.Perm (Fin 3)) : R := if ρ = ρ' ∨ (ρ 0 = ρ' 2 ∧ ρ 2 = ρ' 0) then 1 else -1
def E3match (x : Fin 3 → Fin 4 → R) (y : Fin 3 → R) : R :=
  ∑ σ : Equiv.Perm (Fin 3), (∏ u, x u (σ u).succ) * ∑ ρ, ∑ ρ', eps ρ ρ' * (ordw x y σ ρ * ordw x y σ ρ')

/-- Third piece: the 18 cubes. `τ 0` is not joined to `c`, `τ 1` not to `z_{σ 1}`, `τ 2` not to `z_{σ 2}`, `d` not to `z_{σ 0}`
(each cube is counted twice, by `(σ, τ)` and with 1, 2 exchanged, hence 2 instead of 4). -/
def E3cube (x : Fin 3 → Fin 4 → R) (y : Fin 3 → R) : R :=
  2 * ∑ σ : Equiv.Perm (Fin 3), ∑ τ : Equiv.Perm (Fin 3),
    (x (τ 0) 1 * x (τ 0) 2 * x (τ 0) 3) * (x (τ 1) 0 * x (τ 1) (σ 0).succ * x (τ 1) (σ 2).succ)
      * (x (τ 2) 0 * x (τ 2) (σ 0).succ * x (τ 2) (σ 1).succ) * (y (σ 1) * y (σ 2))

def E3 (x : Fin 3 → Fin 4 → R) (y : Fin 3 → R) : R := E3det x y + E3match x y + E3cube x y

section Kernel
variable {N : ℕ} (x : Fin N → Fin 4 → R) (y : Fin 3 → R)

/-- The outside vertices not in `I`, with masses `m`. -/
def rest (I : Finset (Fin N)) (m : Fin N → R) : List (Fin 5 → R) :=
  ((List.finRange N).filter (· ∉ I)).map fun u => Fin.snoc (x u) (m u)

def K0 (m m' : Fin N → R) : R :=
  Gy y (fun j => val (rest x ∅ m) (am0 y j)) (fun j => val (rest x ∅ m') (am0 y j))
def Q1 (u : Fin N) (s : Ix) (m : Fin N → R) (j : Fin 3) : R :=
  lin (x u) s fun a b => val (rest x {u} m) (am1 (y + xz (x u)) j a b)
def K1 (m m' : Fin N → R) : R := ∑ u, ∑ s, co (x u) s * Gy y (Q1 x y u s m) (Q1 x y u s m')
def Q2 (u v : Fin N) (s t : Ix) (m : Fin N → R) (j : Fin 3) : R :=
  lin (x u) s fun a b => lin (x v) t fun a' b' =>
    val (rest x {u, v} m) (am2 (y + xz (x u) + xz (x v)) j a b a' b')
def K2 (m m' : Fin N → R) : R := ∑ u, ∑ v, if u < v then
  ∑ s, ∑ t, co (x u) s * co (x v) t * Gy y (Q2 x y u v s t m) (Q2 x y u v s t m') else 0
/-- The product of `1 + weights + mass` over the other outside vertices. -/
def ell (I : Finset (Fin N)) (m : Fin N → R) : R := ∏ u ∈ univ \ I, (1 + ∑ i, x u i + m u)
def K3 (m m' : Fin N → R) : R := ∑ u, ∑ v, ∑ t, if u < v ∧ v < t then
  E3 ![x u, x v, x t] y * (ell x {u, v, t} m * ell x {u, v, t} m') else 0

/-- The kernel. `K(m, m) = R(m)`, `K(0, m) = Z(0) A(m)`. -/
def Ker (m m' : Fin N → R) : R := K0 x y m m' + K1 x y m m' + K2 x y m m' + K3 x y m m'
/-- The five partition sums of `{c, d, g}`. -/
def PS (m : Fin N → R) (k : Fin 5) : R := val (rest x ∅ m) (cl y k)
end Kernel

end
end CoverFour
