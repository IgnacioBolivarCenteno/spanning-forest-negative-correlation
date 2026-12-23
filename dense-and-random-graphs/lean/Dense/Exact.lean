import Dense.ForestSums
import Dense.Minor

/-!
# The exact formula: forests as a sum over sets of vertices

`mt L S` is the signed sum over the partial matchings of `S`, `cf r p L S` adds a set `A` of marks with weights `p` and the factor
`r |A|`. `LL p L` is the Laplacian of the list `L` of edges, bordered by `p` (index `none`). For `r k = (k+1)!` and `∑ p = 1`

  `∑ over forests of w(F) = - ∑ over S of cf(S) · (principal minor of LL on the complement of S and none)`.

The proof is by deletion and contraction; no matrix-tree theorem is used.
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Matrix

namespace Dense
universe u
section
variable {V : Type u} [DecidableEq V]

/-- Signed sum over the partial matchings of `S` by edges of `L`. -/
def mt : List (Ed V) → Finset V → ℝ
  | [], _ => 1
  | e :: L, S => mt L S - if e.a ≠ e.b ∧ e.a ∈ S ∧ e.b ∈ S then e.w * mt L ((S.erase e.a).erase e.b) else 0

/-- The coefficient of `S`. -/
def cf (r : ℕ → ℝ) (p : V → ℝ) (L : List (Ed V)) (S : Finset V) : ℝ :=
  ∑ A ∈ S.powerset, r A.card * (∏ i ∈ A, p i) * mt L (S \ A)

/-- Contraction of `b` into `a`. -/
def ctr (a b : V) (x : V) : V := if x = b then a else x
/-- The weights after contraction. -/
def cp (a b : V) (p : V → ℝ) (x : V) : ℝ := if x = a then p a + p b else p x

theorem mt_ctr {a b : V} (hab : a ≠ b) (L : List (Ed V)) : ∀ B : Finset V, a ∉ B → b ∉ B →
    mt (L.map (Ed.mp (ctr a b))) B = mt L B ∧
    mt (L.map (Ed.mp (ctr a b))) (insert a B) = mt L (insert a B) + mt L (insert b B) - mt L B := by
  induction L with
  | nil => intro B _ _; simp [mt]
  | cons e L ih =>
    intro B ha hb
    have key : ∀ u v : V, u ≠ v → u ∈ B → v ∈ B → a ∉ (B.erase u).erase v ∧ b ∉ (B.erase u).erase v := by
      intro u v _ _ _; simp [ha, hb]
    obtain ⟨i1, i2⟩ := ih B ha hb
    have hba : b ≠ a := hab.symm
    simp only [List.map_cons, mt, Ed.mp, i1, i2]
    obtain ⟨u, v, w⟩ := e
    simp only
    by_cases hua : u = a
    · subst hua
      by_cases hvb : v = b
      · subst hvb; simp [ctr, hab, hba, ha, hb]
      by_cases hvu : v = u
      · subst hvu; simp [ctr, hab]
      have e1 : ∀ x, ((insert u x : Finset V).erase u) = x.erase u := by intro x; ext y; by_cases h : y = u <;> simp [h]
      have h1 := ih (B.erase v) (by simp [ha]) (by simp [hb])
      by_cases hvB : v ∈ B
      · simp [ctr, hab, hvb, hvu, Ne.symm hvu, ha, hb, hvB, e1, Finset.erase_eq_of_notMem ha, h1.1]; ring
      · simp [ctr, hab, hvb, hvu, Ne.symm hvu, ha, hb, hvB]
    by_cases hub : u = b
    · subst hub
      by_cases hva : v = a
      · subst hva; simp [ctr, hab, hba, ha, hb]
      by_cases hvu : v = u
      · subst hvu; simp [ctr, hab]
      have e1 : ∀ x, ((insert u x : Finset V).erase u) = x.erase u := by intro x; ext y; by_cases h : y = u <;> simp [h]
      have e2 : ∀ x, ((insert a x : Finset V).erase a) = x.erase a := by intro x; ext y; by_cases h : y = a <;> simp [h]
      have h1 := ih (B.erase v) (by simp [ha]) (by simp [hb])
      by_cases hvB : v ∈ B
      · simp [ctr, hab, hva, Ne.symm hva, hvu, Ne.symm hvu, hba, ha, hb, hvB, e1, e2, Finset.erase_eq_of_notMem ha,
          Finset.erase_eq_of_notMem hb, h1.1]; ring
      · simp [ctr, hab, hva, Ne.symm hva, hvu, Ne.symm hvu, hba, ha, hb, hvB]
    by_cases hva : v = a
    · subst hva
      have e1 : ∀ x : Finset V, ((insert v x : Finset V).erase u).erase v = (x.erase u).erase v := by
        intro x; ext y; by_cases h : y = v <;> simp [h]
      have h1 := ih (B.erase u) (by simp [ha]) (by simp [hb])
      have e3 : (B.erase u).erase v = B.erase u := Finset.erase_eq_of_notMem (by simp [ha])
      by_cases huB : u ∈ B
      · simp [ctr, hab, hua, hub, Ne.symm hua, ha, hb, huB, e1, e3, h1.1]; ring
      · simp [ctr, hab, hua, hub, Ne.symm hua, ha, hb, huB]
    by_cases hvb : v = b
    · subst hvb
      have e1 : ∀ x : Finset V, ((insert v x : Finset V).erase u).erase v = (x.erase u).erase v := by
        intro x; ext y; by_cases h : y = v <;> simp [h]
      have e2 : ∀ x : Finset V, ((insert a x : Finset V).erase u).erase a = (x.erase u).erase a := by
        intro x; ext y; by_cases h : y = a <;> simp [h]
      have h1 := ih (B.erase u) (by simp [ha]) (by simp [hb])
      have e3 : (B.erase u).erase v = B.erase u := Finset.erase_eq_of_notMem (by simp [hb])
      have e4 : (B.erase u).erase a = B.erase u := Finset.erase_eq_of_notMem (by simp [ha])
      by_cases huB : u ∈ B
      · simp [ctr, hab, hba, hua, hub, Ne.symm hua, ha, hb, huB, e1, e2, e3, e4, h1.1]; ring
      · simp [ctr, hab, hba, hua, hub, Ne.symm hua, ha, hb, huB]
    have c1 : ctr a b u = u := by simp [ctr, hub]
    have c2 : ctr a b v = v := by simp [ctr, hvb]
    rw [c1, c2]
    by_cases h : u ≠ v ∧ u ∈ B ∧ v ∈ B
    · obtain ⟨j1, j2⟩ := ih ((B.erase u).erase v) (by simp [ha]) (by simp [hb])
      have e1 : ((insert a B : Finset V).erase u).erase v = insert a ((B.erase u).erase v) := by
        ext y; simp only [mem_erase, mem_insert]; grind
      have e2 : ((insert b B : Finset V).erase u).erase v = insert b ((B.erase u).erase v) := by
        ext y; simp only [mem_erase, mem_insert]; grind
      have h2 : u ≠ v ∧ u ∈ insert a B ∧ v ∈ insert a B := by simp [h]
      have h3 : u ≠ v ∧ u ∈ insert b B ∧ v ∈ insert b B := by simp [h]
      simp only [if_pos h, if_pos h2, if_pos h3, e1, e2, j1, j2]
      exact ⟨trivial, by ring⟩
    · have h2 : ¬ (u ≠ v ∧ u ∈ insert a B ∧ v ∈ insert a B) := by
        simpa [mem_insert, hua, hva] using h
      have h3 : ¬ (u ≠ v ∧ u ∈ insert b B ∧ v ∈ insert b B) := by
        simpa [mem_insert, hub, hvb] using h
      simp only [if_neg h, if_neg h2, if_neg h3]
      exact ⟨trivial, by ring⟩

theorem cf_cons (r : ℕ → ℝ) (p : V → ℝ) (e : Ed V) (L : List (Ed V)) (S : Finset V) :
    cf r p (e :: L) S = cf r p L S -
      if e.a ≠ e.b ∧ e.a ∈ S ∧ e.b ∈ S then e.w * cf r p L ((S.erase e.a).erase e.b) else 0 := by
  have h1 : cf r p (e :: L) S = cf r p L S - ∑ A ∈ S.powerset, r A.card * (∏ i ∈ A, p i) *
      (if e.a ≠ e.b ∧ e.a ∈ S \ A ∧ e.b ∈ S \ A then e.w * mt L (((S \ A).erase e.a).erase e.b) else 0) := by
    simp only [cf, mt, mul_sub, Finset.sum_sub_distrib]
  rw [h1]; congr 1
  split_ifs with h
  · obtain ⟨h0, ha, hb⟩ := h
    have hs : ((S.erase e.a).erase e.b).powerset ⊆ S.powerset :=
      Finset.powerset_mono.2 ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
    rw [cf, Finset.mul_sum, ← Finset.sum_subset hs]
    · apply Finset.sum_congr rfl
      intro A hA
      have hA' := Finset.mem_powerset.1 hA
      have a1 : e.a ∉ A := fun h => by simpa using hA' h
      have b1 : e.b ∉ A := fun h => by simpa using hA' h
      rw [if_pos ⟨h0, by simp [ha, a1], by simp [hb, b1]⟩]
      have : ((S \ A).erase e.a).erase e.b = (S.erase e.a).erase e.b \ A := by ext x; simp; tauto
      rw [this]; ring
    · intro A hA hA'
      rw [if_neg, mul_zero]
      rintro ⟨-, a1, b1⟩
      apply hA'
      rw [Finset.mem_powerset] at hA ⊢
      intro x hx
      simp only [mem_sdiff] at a1 b1
      simp only [mem_erase]
      exact ⟨fun h => b1.2 (h ▸ hx), fun h => a1.2 (h ▸ hx), hA hx⟩
  · apply Finset.sum_eq_zero
    intro A _
    rw [if_neg, mul_zero]
    rintro ⟨h0, a1, b1⟩
    exact h ⟨h0, (mem_sdiff.1 a1).1, (mem_sdiff.1 b1).1⟩

theorem cf_insert (r : ℕ → ℝ) (p : V → ℝ) (L : List (Ed V)) {a : V} {B : Finset V} (ha : a ∉ B) :
    cf r p L (insert a B) = ∑ A ∈ B.powerset, r A.card * (∏ i ∈ A, p i) * mt L (insert a (B \ A)) +
      p a * ∑ A ∈ B.powerset, r (A.card + 1) * (∏ i ∈ A, p i) * mt L (B \ A) := by
  rw [cf, Finset.sum_powerset_insert ha, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro A hA
    have a1 : a ∉ A := fun h => ha (Finset.mem_powerset.1 hA h)
    rw [Finset.insert_sdiff_of_notMem _ a1]
  · apply Finset.sum_congr rfl
    intro A hA
    have a1 : a ∉ A := fun h => ha (Finset.mem_powerset.1 hA h)
    have : insert a B \ insert a A = B \ A := by
      ext x; simp only [mem_sdiff, mem_insert]; grind
    rw [this, Finset.card_insert_of_notMem a1, Finset.prod_insert a1]; ring

theorem prod_cp {a b : V} (p : V → ℝ) {A : Finset V} (ha : a ∉ A) : ∏ i ∈ A, cp a b p i = ∏ i ∈ A, p i :=
  Finset.prod_congr rfl fun i hi => by rw [cp, if_neg]; rintro rfl; exact ha hi

theorem cf_ctr (r : ℕ → ℝ) (p : V → ℝ) {a b : V} (hab : a ≠ b) (L : List (Ed V)) {B : Finset V} (ha : a ∉ B) (hb : b ∉ B) :
    cf r (cp a b p) (L.map (Ed.mp (ctr a b))) B = cf r p L B ∧
    cf r (cp a b p) (L.map (Ed.mp (ctr a b))) (insert a B) = cf r p L (insert a B) + cf r p L (insert b B) - cf r p L B := by
  have hA : ∀ A ∈ B.powerset, a ∉ A ∧ a ∉ B \ A ∧ b ∉ B \ A := fun A h =>
    ⟨fun h' => ha (Finset.mem_powerset.1 h h'), fun h => ha (mem_sdiff.1 h).1, fun h => hb (mem_sdiff.1 h).1⟩
  constructor
  · apply Finset.sum_congr rfl
    intro A h
    rw [prod_cp p (hA A h).1, (mt_ctr hab L _ (hA A h).2.1 (hA A h).2.2).1]
  · rw [cf_insert _ _ _ ha, cf_insert _ _ _ ha, cf_insert _ _ _ hb, cf]
    have h1 : cp a b p a = p a + p b := by simp [cp]
    rw [h1]
    have h2 : ∑ A ∈ B.powerset, r (A.card + 1) * (∏ i ∈ A, cp a b p i) * mt (L.map (Ed.mp (ctr a b))) (B \ A) =
        ∑ A ∈ B.powerset, r (A.card + 1) * (∏ i ∈ A, p i) * mt L (B \ A) := by
      apply Finset.sum_congr rfl
      intro A h
      rw [prod_cp p (hA A h).1, (mt_ctr hab L _ (hA A h).2.1 (hA A h).2.2).1]
    have h3 : ∑ A ∈ B.powerset, r A.card * (∏ i ∈ A, cp a b p i) * mt (L.map (Ed.mp (ctr a b))) (insert a (B \ A)) =
        ∑ A ∈ B.powerset, r A.card * (∏ i ∈ A, p i) * mt L (insert a (B \ A)) +
        ∑ A ∈ B.powerset, r A.card * (∏ i ∈ A, p i) * mt L (insert b (B \ A)) -
        ∑ A ∈ B.powerset, r A.card * (∏ i ∈ A, p i) * mt L (B \ A) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro A h
      rw [prod_cp p (hA A h).1, (mt_ctr hab L _ (hA A h).2.1 (hA A h).2.2).2]; ring
    rw [h2, h3]; ring

/-! ## The bordered Laplacian -/

/-- The border: `p` in row and column `none`. -/
def bs (p : V → ℝ) : Matrix (Option V) (Option V) ℝ
  | some i, none => p i
  | none, some j => p j
  | _, _ => 0

/-- The Laplacian of `L` bordered by `p`. -/
def LL (p : V → ℝ) : List (Ed V) → Matrix (Option V) (Option V) ℝ
  | [] => bs p
  | e :: L => LL p L + e.w • vecMulVec (bv (some e.a) (some e.b)) (bv (some e.a) (some e.b))

/-- The complement in the index set of `LL`. -/
def up (U : Finset V) : Finset (Option V) := Finset.insertNone U

theorem some_mem_up {U : Finset V} {x : V} : some x ∈ up U ↔ x ∈ U := by simp [up]
theorem up_insert (U : Finset V) (x : V) : up (insert x U) = insert (some x) (up U) := by
  ext y; cases y <;> simp [up]

variable [Fintype V]

theorem mrg_vec (a b : Option V) (x : Option V → ℝ) (i j : Option V) : mrg a b (vecMulVec x x) i j =
    (x i + if i = a then x b else 0) * (x j + if j = a then x b else 0) := by
  rw [mrg_apply]
  simp only [vecMulVec_apply]
  by_cases hi : i = a <;> by_cases hj : j = a <;> simp [hi, hj] <;> ring

theorem LL_ctr (p : V → ℝ) {a b : V} (hab : a ≠ b) (L : List (Ed V)) : ∀ i j : Option V, i ≠ some b → j ≠ some b →
    LL (cp a b p) (L.map (Ed.mp (ctr a b))) i j = mrg (some a) (some b) (LL p L) i j := by
  induction L with
  | nil =>
    intro i j hi hj
    rw [mrg_apply]
    rcases i with _ | i <;> rcases j with _ | j <;> simp [LL, bs, cp]
    · split_ifs with h <;> simp [h]
    · split_ifs with h <;> simp [h]
  | cons e L ih =>
    intro i j hi hj
    have hv : ∀ i : Option V, i ≠ some b → bv (some (ctr a b e.a)) (some (ctr a b e.b)) i =
        bv (some e.a) (some e.b) i + if i = some a then bv (some e.a) (some e.b) (some b) else 0 := by
      intro i hi
      simp only [bv, Pi.sub_apply, Pi.single_apply, ctr]
      rcases i with _ | i
      · simp
      · have hi' : i ≠ b := fun h => hi (by rw [h])
        simp only [Option.some.injEq]
        by_cases h1 : e.a = b <;> by_cases h2 : e.b = b <;> by_cases h3 : i = a <;>
          simp_all [eq_comm] <;> ring
    simp only [List.map_cons, LL, mrg_add, mrg_smul, Matrix.add_apply, Matrix.smul_apply, ih i j hi hj, mrg_vec, vecMulVec_apply,
      Ed.mp, hv i hi, hv j hj]

/-- The right-hand side of the exact formula on the vertex set `W`. -/
def RR (r : ℕ → ℝ) (W : Finset V) (p : V → ℝ) (L : List (Ed V)) : ℝ :=
  - ∑ S ∈ W.powerset, cf r p L S * pm (LL p L) (up (W \ S))

theorem RR_step (r : ℕ → ℝ) (p : V → ℝ) (e : Ed V) (L : List (Ed V)) (hab : e.a ≠ e.b) {W : Finset V} (ha : e.a ∉ W) (hb : e.b ∉ W) :
    RR r (insert e.a (insert e.b W)) p (e :: L) = RR r (insert e.a (insert e.b W)) p L +
      e.w * RR r (insert e.a W) (cp e.a e.b p) (L.map (Ed.mp (ctr e.a e.b))) := by
  obtain ⟨a, b, w⟩ := e
  simp only at hab ha hb ⊢
  have ha' : a ∉ insert b W := by simp [hab, ha]
  simp only [RR, Finset.sum_powerset_insert ha', Finset.sum_powerset_insert ha, Finset.sum_powerset_insert hb]
  rw [← sub_eq_zero]
  simp only [neg_add_rev, mul_neg, mul_add, sub_eq_add_neg, neg_neg, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro S hS
  have aS : a ∉ S := fun h => ha (Finset.mem_powerset.1 hS h)
  have bS : b ∉ S := fun h => hb (Finset.mem_powerset.1 hS h)
  set U := W \ S with hU
  have aU : a ∉ U := fun h => ha (mem_sdiff.1 h).1
  have bU : b ∉ U := fun h => hb (mem_sdiff.1 h).1
  have s1 : insert a (insert b W) \ S = insert a (insert b U) := by
    ext x; simp only [mem_sdiff, mem_insert, hU]; grind
  have s2 : insert a (insert b W) \ insert b S = insert a U := by
    ext x; simp only [mem_sdiff, mem_insert, hU]; grind
  have s3 : insert a (insert b W) \ insert a S = insert b U := by
    ext x; simp only [mem_sdiff, mem_insert, hU]; grind
  have s4 : insert a (insert b W) \ insert a (insert b S) = U := by
    ext x; simp only [mem_sdiff, mem_insert, hU]; grind
  have s5 : insert a W \ S = insert a U := by
    ext x; simp only [mem_sdiff, mem_insert, hU]; grind
  have s6 : insert a W \ insert a S = U := by
    ext x; simp only [mem_sdiff, mem_insert, hU]; grind
  have c1 : cf r p (⟨a, b, w⟩ :: L) S = cf r p L S := by rw [cf_cons, if_neg (by simp [aS])]; ring
  have c2 : cf r p (⟨a, b, w⟩ :: L) (insert a S) = cf r p L (insert a S) := by
    rw [cf_cons, if_neg (by simp [bS, hab.symm])]; ring
  have c3 : cf r p (⟨a, b, w⟩ :: L) (insert b S) = cf r p L (insert b S) := by
    rw [cf_cons, if_neg (by simp [aS, hab])]; ring
  have c4 : cf r p (⟨a, b, w⟩ :: L) (insert a (insert b S)) = cf r p L (insert a (insert b S)) - w * cf r p L S := by
    rw [cf_cons, if_pos (by simp [hab])]
    have : ((insert a (insert b S)).erase a).erase b = S := by
      rw [Finset.erase_insert (by simp [aS, hab]), Finset.erase_insert bS]
    simp only [this]
  obtain ⟨d1, d2⟩ := cf_ctr r p hab L aS bS
  have aU' : some a ∉ up U := by rwa [some_mem_up]
  have bU' : some b ∉ up U := by rwa [some_mem_up]
  have hab' : some a ≠ some b := by simpa using hab
  have p1 : pm (LL p (⟨a, b, w⟩ :: L)) (up (insert a (insert b U))) = pm (LL p L) (up (insert a (insert b U))) +
      w * pm (LL (cp a b p) (L.map (Ed.mp (ctr a b)))) (up (insert a U)) := by
    rw [LL, pm_edge_both _ (by simp [some_mem_up]) (by simp [some_mem_up]) hab']
    congr 2
    have : (up (insert a (insert b U))).erase (some b) = up (insert a U) := by
      rw [up_insert, up_insert, up_insert, Finset.insert_comm, Finset.erase_insert (by simp [bU', hab.symm])]
    rw [this]
    apply pm_congr
    intro i hi j hj
    rw [LL_ctr p hab L i j]
    · rintro rfl; simp [some_mem_up, bU, hab.symm] at hi
    · rintro rfl; simp [some_mem_up, bU, hab.symm] at hj
  have p2 : pm (LL p (⟨a, b, w⟩ :: L)) (up (insert a U)) = pm (LL p L) (up (insert a U)) + w * pm (LL p L) (up U) := by
    rw [LL, pm_edge_left _ (by simp [some_mem_up]) (by simp [some_mem_up, bU, hab.symm])]
    rw [up_insert, Finset.erase_insert aU']
  have p3 : pm (LL p (⟨a, b, w⟩ :: L)) (up (insert b U)) = pm (LL p L) (up (insert b U)) + w * pm (LL p L) (up U) := by
    rw [LL, pm_edge_right _ (by simp [some_mem_up, aU, hab]) (by simp [some_mem_up])]
    rw [up_insert, Finset.erase_insert bU']
  have p4 : pm (LL p (⟨a, b, w⟩ :: L)) (up U) = pm (LL p L) (up U) := by
    rw [LL, pm_edge_none _ aU' bU']
  have p5 : pm (LL (cp a b p) (L.map (Ed.mp (ctr a b)))) (up U) = pm (LL p L) (up U) := by
    apply pm_congr
    intro i hi j hj
    have hib : i ≠ some b := by rintro rfl; exact bU' hi
    have hjb : j ≠ some b := by rintro rfl; exact bU' hj
    have hia : i ≠ some a := by rintro rfl; exact aU' hi
    have hja : j ≠ some a := by rintro rfl; exact aU' hj
    rw [LL_ctr p hab L i j hib hjb, mrg_apply]
    simp [hia, hja]
  simp only [s1, s2, s3, s4, s5, s6, c1, c2, c3, c4, d1, d2, p1, p2, p3, p4, p5]
  ring

end
end Dense
