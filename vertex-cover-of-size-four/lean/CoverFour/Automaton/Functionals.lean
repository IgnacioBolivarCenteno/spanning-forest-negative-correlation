import CoverFour.Model
import CoverFour.Automaton.Machine

/-!
# The automaton for the two identities

`run bl D l` is the functional of a list `l` of outside vertices. The certificates (`PathIdentities/FirstCertificate.lean`, `SecondCertificate.lean`) prove
`run blR (ini tmR y) l 0 0 0 = 0` and `run blZ (ini tmZ y) l 0 0 0 = 0` for every commutative ring, every `y` and every `l`.
The folder `Meaning` proves what these functionals are: for `l = List.ofFn (fun u => Fin.snoc (x u) (m u))`
* `run blR (ini tmR y) l 0 0 0 = 2 * (Rf (PS x y m) - Ker x y m m)`,
* `run blZ (ini tmZ y) l 0 0 0 = Zf (PS x y 0) * PS x y m 1 - Ker x y 0 m`.
Together this gives the identities (I1) and (I2) of `Statements.lean` for every number of outside vertices.

## States
A state is `(L, a, b)`: the level `L` = number of special vertices already met, `a` for the first copy, `b` for the second.
The state is where the evaluation starts: `run bl D l L a b` is the value when the outside vertices of `l` are still to come. The head of
`l` is the first vertex met. All rows and columns outside the tables have the value 0 (`List.getD`).
* Level 0, `a, b < 52`: partitions of `{c, z1, z2, z3, g}`, `par[a]` is the labelling (each terminal has the least element of its block
  as label, so `joinS` keeps this form); `par[0]` is the discrete partition, the start.
* Level 1, `a, b < 34`: classes of triples (partition, mark `(p, q)`, hanging set `H`). For one such triple the
  one-sided function is, for `j`, the coefficient of `w^H` in `val l (am1 (y + w) j p q) (par a)`, `w` = weights of the special vertex at
  `z1, z2, z3`. `rep1[c] = (a, (p, q, H), neg)`: class `c` is `±` this function (minus if `neg`). Triples with equal functions for every `l`
  are one class; triples that are not in the tables have the function 0.
* Level 2, `a, b < 18`: the same with two marks and two hanging sets, `am2 (y + w + w') j p q p' q'`; `rep2`.
* Level 3, column 0 only, rows `t < 56`: the part `K3`. Rows 0 to 9: the polynomials `E1_t(x', x'', y)` = coefficients (up to an integer
  factor) of the monomials of the first special vertex in `E3 ![x, x', x''] y`; rows 10 to 46: the coefficients of these in the second
  special vertex; rows 47 to 55: the nine monomials in `y` (`y3`). Vertices that are not special give the factor `(1 + sum x)^2` (`k3R`), or
  `(1 + sum without mass) (1 + sum)` (`k3Z`). Level 3 is entered from `(0, 0, 0)` only (`b03`).

## Tables
A table (`Tb`) is a list of rows; the row of `a` lists the transitions from `a`. An entry `e0 c t` means `+ x^c` times the target `t`, `e1 c t`
means `- x^c`; `c` is the exponent vector in base 3 (`dg`, `mon`), the place 4 (81) is the mass.
* `st0, st1, st2`: an ordinary vertex joined to the set `S` of blocks, `x^c = prod of x i over S` (all 32 sets `S` that are transversal;
  `S = {}` and `|S| = 1` leave the state unchanged). For `st0` this is literally `att`.
* `sp0[k], sp1[k]`: a special vertex with the edge set number `k` in the order of `cos` (`inl 0, 1, 2, 3`, then `inr (0,1), (0,2), (0,3), (1,2),
  (1,3), (2,3)`). For `inl i` the entries are `x^c = x p * prod of x over H`, target the class with mark `(i, p)`, `p ≠ i` (this is `lin`);
  for `inr (i, j)`: `x^c = prod of x over H`, mark `(i, j)`. The common factor `co x s` is in the first copy only (`addc`).
* `yR, yA*, yP*, yB*, y3`: the empty list, monomials in `y`. `yR[a]`: the sets `S` of `cl`, target = `kind`. `yA L`: amplitude with its last edge
  `y j`; `yP L[j], yB L[j]`: for one `j`, with and without `y j`; so the blocks of `blN` at level `L` give `Gy`.

## Operators
`op x bl D` is one vertex: for a state of level `L` the sum over the blocks `bl[L]`; a block is the tensor product of a table for the first copy
and a table for the second. `ini tm y` is the empty list (the same construction with `y` in place of `x`, and constants `tm`:
the matrix of twice the symmetrized `Rf` and `-2` for (I1); the matrix of `Zf p * p' 1` and `-1` for (I2)).

## Certificate and check
`fillR ru P` is the functional in which every state is the combination, given by the rules `ru`, of 256 (I1) or 824 (I2) pivot states with values
`P`. The check says: the operator maps functionals of this form to functionals of this form, and the empty list has this form.
The rule of the start state is empty, hence the value 0. In the kernel the 243 monomials and a group of `g` pivots are packed into one
number (base `2 ^ bits`); `Soundness.lean` proves that this is enough (`cert_sound`).
-/

open Finset

namespace CoverFour.Automaton
open En

section
variable {R : Type*} [CommRing R]

/-- Digit `i` of the code `c` in base 3: the exponent of `x i`. -/
def dg (c : ℕ) (i : Fin 5) : ℕ := c / 3 ^ (i : ℕ) % 3
/-- The monomial of code `c`. -/
def mon (x : Fin 5 → R) (c : ℕ) : R := ∏ i, x i ^ dg c i
/-- The value `± x^c` of an entry. -/
def En.val (x : Fin 5 → R) : En → R | e0 c _ => mon x c | e1 c _ => -mon x c

/-- A state is (level, row, column); a functional gives a value to every state. -/
abbrev St (R : Type*) := ℕ → ℕ → ℕ → R

/-- Sum over the entries of row `a` of a table. -/
def sum1 (x : Fin 5 → R) (T : Tb) (a : ℕ) (f : ℕ → R) : R := ((T.getD a []).map fun e => e.val x * f e.t).sum
/-- One block. -/
def opB (x : Fin 5 → R) (B : Blk) (D : St R) (a b : ℕ) : R :=
  sum1 x B.A a fun a' => sum1 x B.B b fun b' => D B.dst a' b'
/-- The operator of one outside vertex with weights `x` (mass in place 4). -/
def op (x : Fin 5 → R) (bl : List (List Blk)) (D : St R) : St R :=
  fun L a b => ((bl.getD L []).map fun B => opB x B D a b).sum
/-- All outside vertices, the head of the list last. -/
def run (bl : List (List Blk)) (D : St R) (l : List (Fin 5 → R)) : St R := l.foldr (fun x D => op x bl D) D

/-- The integer of a `Num`. -/
def Num.v : Num → ℤ | .z => 0 | .p a b => a - b
/-- A list of matrices of numbers as a functional. -/
def tmv (T : List (Mat Num)) : St R := fun L a b => (((((T.getD L []).getD a []).getD b .z).v : ℤ) : R)
/-- The values for the empty list of outside vertices. -/
def ini (tm : List (Mat Num)) (y : Fin 3 → R) : St R := op ![y 0, y 1, y 2, 0, 0] blN (tmv tm)

/-- A combination of the pivot values `P`. -/
def comR (P : ℕ → R) (r : List ℕ) : R := (r.map fun c => ((((c % 1024 : ℕ) : ℤ) - 512 : ℤ) : R) * P (c / 1024)).sum
/-- The functional with pivot values `P` that satisfies all rules. -/
def fillR (ru : Rules) (P : ℕ → R) : St R := fun L a b => comR P (((ru.getD L []).getD a []).getD b [])

end
end CoverFour.Automaton
