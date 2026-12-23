import CoverFour.Automaton.Tables

/-!
# The computation that the kernel carries out (no Mathlib)

Everything here is evaluated by `decide +kernel` in the certificate files. The meaning of tables, blocks and rules is explained in
`Functionals.lean`; the proof that a successful check is what we want is in `Soundness.lean`. All recursions are written with
the recursors directly, because the compiled form of structural recursion is several times slower in the kernel.
-/

namespace CoverFour.Automaton
open En

abbrev Mat (α : Type) := List (List α)

/-- One summand of the operator of a vertex: from a pair `(a, b)` of the source level to pairs of the level `dst`, which has
`hgt` rows and `wid` columns; `A` is the table of the first copy, `B` that of the second. -/
structure Blk where
  dst : Nat
  hgt : Nat
  wid : Nat
  A : Tb
  B : Tb

/-! ## Assembling the blocks from the tables -/

/-- Codes of the edge sets `s` at a special vertex: `{0}, {1}, {2}, {3}, {0,1}, {0,2}, {0,3}, {1,2}, {1,3}, {2,3}`. -/
def cos : List Nat := [1, 3, 9, 27, 4, 10, 28, 12, 30, 36]
def En.c : En → Nat | e0 c _ => c | e1 c _ => c
def En.t : En → Nat | e0 _ t => t | e1 _ t => t
/-- Multiply all monomials of a table by the monomial `k`. -/
def addc (k : Nat) (T : Tb) : Tb := T.map (·.map fun e => match e with | e0 c t => e0 (c + k) t | e1 c t => e1 (c + k) t)
/-- Leave out the monomials that contain the mass `x 4`. -/
def noM (T : Tb) : Tb := T.map (·.filter fun e => Nat.blt e.c 81)
/-- The table with the single entry `1`, from 0 to 0. -/
def one1 : Tb := [[e0 0 0]]
/-- From level 0 to level 3: only from the pair (0, 0) of discrete partitions. -/
def b03 : Blk := ⟨3, 56, 1, [k30], one1⟩
/-- The blocks for (I1), listed by source level. -/
def blR : List (List Blk) := [
  ⟨0, 52, 52, st0, st0⟩ :: b03 :: List.zipWith (fun k T => ⟨1, 34, 34, addc k T, T⟩) cos sp0,
  ⟨1, 34, 34, st1, st1⟩ :: List.zipWith (fun k T => ⟨2, 18, 18, addc k T, T⟩) cos sp1,
  [⟨2, 18, 18, st2, st2⟩], [⟨3, 56, 1, k3R, one1⟩]]
/-- The blocks for (I2): the first copy has mass 0. -/
def blZ : List (List Blk) := [
  ⟨0, 52, 52, noM st0, st0⟩ :: b03 :: List.zipWith (fun k T => ⟨1, 34, 34, addc k T, T⟩) cos sp0,
  ⟨1, 34, 34, noM st1, st1⟩ :: List.zipWith (fun k T => ⟨2, 18, 18, addc k T, T⟩) cos sp1,
  [⟨2, 18, 18, noM st2, st2⟩], [⟨3, 56, 1, k3Z, one1⟩]]
/-- The blocks of the empty list (the variables are now `y 0, y 1, y 2`): the target level 0 holds a 5 x 5 matrix, the target
level 1 a single number. -/
def blN : List (List Blk) := [
  ⟨0, 5, 5, yR, yR⟩ :: ⟨1, 1, 1, yA0, yA0⟩ :: List.zipWith (fun P B => ⟨1, 1, 1, P, B⟩) yP0 yB0,
  ⟨1, 1, 1, yA1, yA1⟩ :: List.zipWith (fun P B => ⟨1, 1, 1, P, B⟩) yP1 yB1,
  ⟨1, 1, 1, yA2, yA2⟩ :: List.zipWith (fun P B => ⟨1, 1, 1, P, B⟩) yP2 yB2,
  [⟨1, 1, 1, y3, one1⟩]]

/-! ## Numbers and the machine -/

/-- The integer `a - b`; `z` is zero. -/
inductive Num | z | p (a b : Nat)

noncomputable section

def mp {α β : Type} (f : α → β) (l : List α) : List β := List.rec [] (fun a _ ih => f a :: ih) l
def nth {α : Type} (d : α) (l : List α) : Nat → α :=
  List.rec (fun _ => d) (fun a _ ih n => Nat.rec a (fun n _ => ih n) n) l
def fld {α β : Type} (f : α → β → β) (b : β) (l : List α) : β := List.rec b (fun a _ ih => f a ih) l

def ladd (x y : Num) : Num := Num.rec y (fun a b => Num.rec (.p a b) (fun c d => .p (Nat.add a c) (Nat.add b d)) y) x
/-- multiply by `2 ^ s` -/
def lshl (s : Nat) (x : Num) : Num := Num.rec .z (fun a b => .p (Nat.shiftLeft a s) (Nat.shiftLeft b s)) x
/-- multiply by `- 2 ^ s` -/
def lneg (s : Nat) (x : Num) : Num := Num.rec .z (fun a b => .p (Nat.shiftLeft b s) (Nat.shiftLeft a s)) x
/-- multiply by `c - 512` -/
def lsm (c : Nat) (x : Num) : Num :=
  Num.rec .z (fun a b => bif Nat.ble 512 c then .p (Nat.mul a (Nat.sub c 512)) (Nat.mul b (Nat.sub c 512))
    else .p (Nat.mul b (Nat.sub 512 c)) (Nat.mul a (Nat.sub 512 c))) x
def leq (x y : Num) : Bool :=
  Num.rec (Num.rec true (fun c d => Nat.beq c d) y)
    (fun a b => Num.rec (Nat.beq a b) (fun c d => Nat.beq (Nat.add a d) (Nat.add b c)) y) x

/-- Sum of rows and of matrices; missing entries are zero. -/
def zadd (l : List Num) : List Num → List Num :=
  List.rec (fun m => m) (fun a _ ih m => List.rec (a :: ih []) (fun b m _ => ladd a b :: ih m) m) l
def madd (l : Mat Num) : Mat Num → Mat Num :=
  List.rec (fun m => m) (fun a _ ih m => List.rec (a :: ih []) (fun b m _ => zadd a b :: ih m) m) l

def term (w : Nat) (M : Mat Num) (e : En) : List Num :=
  En.rec (fun c t => mp (lshl (Nat.mul w c)) (nth [] M t)) (fun c t => mp (lneg (Nat.mul w c)) (nth [] M t)) e
/-- Row `a` of the result is the sum over the entries `e` of row `a` of the table of `± 2 ^ (w c)` times row `t` of `M`. -/
def side (w : Nat) (T : Tb) (M : Mat Num) : Mat Num := mp (fld (fun e acc => zadd (term w M e) acc) []) T
def hd (l : List Num) : Num := List.rec .z (fun a _ _ => a) l
def tl (l : List Num) : List Num := List.rec [] (fun _ m _ => m) l
/-- Transpose; `n` = number of columns of `M`. -/
def tr (n : Nat) (M : Mat Num) : Mat Num := Nat.rec (fun _ => []) (fun _ ih M => mp hd M :: ih (mp tl M)) n M

def blk (w : Nat) (D : List (Mat Num)) (b : Blk) : Mat Num :=
  side w b.A (tr b.hgt (side w b.B (tr b.wid (nth [] D b.dst))))
/-- The operator of one vertex on numbers, with `2 ^ (w c)` for the monomial of code `c`. -/
def step (w : Nat) (bl : List (List Blk)) (D : List (Mat Num)) : List (Mat Num) :=
  mp (fld (fun b acc => madd (blk w D b) acc) []) bl

/-! ## Rules -/

/-- For every state (level, row, column) a list of numbers `1024 k + 512 + coefficient`: the state as a combination of pivots. -/
abbrev Rules := List (Mat (List Nat))
/-- For every pivot a combination of states `(512 + coefficient, level, row, column)`. -/
abbrev Pick := List (List (Nat × Nat × Nat × Nat))

def chunk {α : Type} (fuel : Nat) (l : List α) : Mat α :=
  Nat.rec (fun _ => []) (fun _ ih l => l.take 32 :: ih (l.drop 32)) fuel l
def at2 (C : Mat Num) (i : Nat) : Num := nth .z (nth [] C (Nat.div i 32)) (Nat.mod i 32)
def comb (C : Mat Num) (r : List Nat) : Num :=
  fld (fun c acc => ladd (lsm (Nat.mod c 1024) (at2 C (Nat.div c 1024))) acc) .z r
/-- The same when the pivot `k` has the value `2 ^ (bits (k - k0))` for `lo ≤ 1024 k < hi` and zero otherwise. -/
def combU (lo hi bits k0 : Nat) (r : List Nat) : Num :=
  fld (fun c acc => bif Nat.ble lo c then bif Nat.ble hi c then acc else
    ladd (lsm (Nat.mod c 1024) (.p (Nat.shiftLeft 1 (Nat.mul bits (Nat.sub (Nat.div c 1024) k0))) 0)) acc else acc) .z r
def fill (ru : Rules) (C : Mat Num) : List (Mat Num) := mp (mp (mp (comb C))) ru
def fillU (ru : Rules) (bits k0 g : Nat) : List (Mat Num) := mp (mp (mp (combU (1024 * k0) (1024 * (k0 + g)) bits k0))) ru
def pick (pv : Pick) (D : List (Mat Num)) : List Num :=
  mp (fld (fun q acc => ladd (lsm q.1 (nth .z (nth [] (nth [] D q.2.1) q.2.2.1) q.2.2.2)) acc) .z) pv

/-- Equality of the values; missing entries are zero. -/
def eqR (l : List Num) : List Num → Bool :=
  List.rec (fun m => List.rec true (fun b _ ih => leq .z b && ih) m)
    (fun a _ ih m => List.rec (leq a .z && ih []) (fun b m _ => leq a b && ih m) m) l
def eqM (l : Mat Num) : Mat Num → Bool :=
  List.rec (fun m => List.rec true (fun b _ ih => eqR [] b && ih) m)
    (fun a _ ih m => List.rec (eqR a [] && ih []) (fun b m _ => eqR a b && ih m) m) l
def eqMs (l : List (Mat Num)) : List (Mat Num) → Bool :=
  List.rec (fun m => List.rec true (fun b _ ih => eqM [] b && ih) m)
    (fun a _ ih m => List.rec (eqM a [] && ih []) (fun b m _ => eqM a b && ih m) m) l

/-- `step D` satisfies the rules. -/
def chkD (bl : List (List Blk)) (ru : Rules) (pv : Pick) (w : Nat) (D : List (Mat Num)) : Bool :=
  (fun D' => eqMs (fill ru (chunk 32 (pick pv D'))) D') (step w bl D)
/-- The check for the pivots `k0 ≤ k < k0 + g`, all 243 monomials and all states at once. -/
def chk (bl : List (List Blk)) (ru : Rules) (pv : Pick) (bits k0 g : Nat) : Bool :=
  chkD bl ru pv (bits * g) (fillU ru bits k0 g)

/-- Final values for (I1): twice the symmetric matrix of `Rf`, and `-2`. -/
def tmR : List (Mat Num) := [[[.z, .p 1 0, .z, .z, .p 0 1], [.p 1 0, .p 2 0, .p 1 0, .p 1 0, .z], [.z, .p 1 0, .z, .p 1 0, .z],
  [.z, .p 1 0, .p 1 0, .z, .z], [.p 0 1, .z, .z, .z, .z]], [[.p 0 2]]]
/-- Final values for (I2): `Zf p₀ * p 1`, and `-1`. -/
def tmZ : List (Mat Num) := [[[.z, .p 1 0], [.z, .p 1 0], [.z, .p 1 0], [.z, .p 1 0], [.z, .p 1 0]], [[.p 0 1]]]

end
end CoverFour.Automaton
