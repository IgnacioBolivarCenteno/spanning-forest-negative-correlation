import ThreeVertices.CubeStatements
import ThreeVertices.GluingStatements
import ThreeVertices.TableProduct
import ThreeVertices.Graphs.PartitionFacts

/-!
# Gluing of graphs at the terminals (Lemma 2.1)

Two forests that share only terminals form a forest exactly if their partitions of the terminals join without a cycle. So
the table of a union is the product of the tables.
-/

open KGW KGW.PS ForestCorrelations Finset Matrix
open scoped Classical

namespace Three
universe u v

namespace GraphAux
variable {V : Type u} {E : Type v} (G : Network V E) (t : Fin 4 → V)

/-- `F` induces the partition number `k` on the terminals. -/
def Cl (k : Fin 15) (F : Finset E) : Prop := ∀ i j, Conn G F (t i) (t j) ↔ cn k i j = true

theorem conn_comm {F : Finset E} {x y : V} : Conn G F x y ↔ Conn G F y x := ⟨conn_symm G, conn_symm G⟩

theorem Cl_iff (k : Fin 15) (F : Finset E) : Cl G t k F ↔
    ((Conn G F (t 0) (t 1) ↔ cn k 0 1 = true) ∧ (Conn G F (t 0) (t 2) ↔ cn k 0 2 = true) ∧
     (Conn G F (t 0) (t 3) ↔ cn k 0 3 = true) ∧ (Conn G F (t 1) (t 2) ↔ cn k 1 2 = true) ∧
     (Conn G F (t 1) (t 3) ↔ cn k 1 3 = true) ∧ (Conn G F (t 2) (t 3) ↔ cn k 2 3 = true)) := by
  constructor
  · intro h; exact ⟨h _ _, h _ _, h _ _, h _ _, h _ _, h _ _⟩
  · rintro ⟨h01, h02, h03, h12, h13, h23⟩ i j
    have r : ∀ i, Conn G F (t i) (t i) ↔ cn k i i = true :=
      fun i => iff_of_true (conn_refl G F _) (cn_refl k i)
    have s : ∀ i j, (Conn G F (t i) (t j) ↔ cn k i j = true) → (Conn G F (t j) (t i) ↔ cn k j i = true) := by
      intro i j h; rw [conn_comm G, h, cn_symm]
    fin_cases i <;> fin_cases j <;>
      first | exact r _ | assumption | exact s _ _ (by assumption)

theorem Cl_exists (F : Finset E) : ∃ k, Cl G t k F := by
  have tr : ∀ x y z : V, tri (decide (Conn G F x y)) (decide (Conn G F y z)) (decide (Conn G F x z)) = true := by
    intro x y z
    have h1 := @conn_trans V E G F x y z
    have h2 := @conn_trans V E G F y x z
    have h3 := @conn_trans V E G F x z y
    rw [conn_comm G (x := y) (y := x)] at h2
    rw [conn_comm G (x := z) (y := y)] at h3
    unfold tri
    by_cases a : Conn G F x y <;> by_cases b : Conn G F y z <;> by_cases c : Conn G F x z <;> simp_all
  obtain ⟨k, h01, h02, h03, h12, h13, h23⟩ := ex_cls _ _ _ _ _ _ (tr (t 0) (t 1) (t 2)) (tr (t 0) (t 1) (t 3))
    (tr (t 0) (t 2) (t 3)) (tr (t 1) (t 2) (t 3))
  refine ⟨k, (Cl_iff G t k F).2 ?_⟩
  rw [h01, h02, h03, h12, h13, h23]
  simp only [decide_eq_true_eq, and_self]

theorem Cl_unique {k l : Fin 15} {F : Finset E} (h : Cl G t k F) (h' : Cl G t l F) : k = l := by
  apply cn_uniq; intro i j; rw [Bool.eq_iff_iff, ← h i j, ← h' i j]

theorem tab_st (m : Finset (Fin 6) → ℝ) (k : Fin 15) :
    (![m {0,1,2,3,4,5}, m {0,2,4}, m {0,3,5}, m {0,1}, m {0}, m {1,2,3}, m {2,5}, m {2}, m {3,4},
      m {1,4,5}, m {4}, m {3}, m {5}, m {1}, m ∅] : Tab) k = m (st k) := by
  fin_cases k <;> rfl

theorem bits_iff (k : Fin 15) (F : Finset E) : Full.bitsF G t F = st k ↔ Cl G t k F := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := st_spec k
  refine (Full.bitsF_eq_iff G t F (st k)).trans (Iff.trans ?_ (Cl_iff G t k F).symm)
  constructor
  · rintro ⟨a0, a1, a2, a3, a4, a5⟩
    exact ⟨a0.trans h0, a2.trans h2, a3.trans h3, a4.trans h4, a5.trans h5, a1.trans h1⟩
  · rintro ⟨a0, a2, a3, a4, a5, a1⟩
    exact ⟨a0.trans h0.symm, a1.trans h1.symm, a2.trans h2.symm, a3.trans h3.symm, a4.trans h4.symm,
      a5.trans h5.symm⟩

/-- Every entry of the table is a mass. -/
theorem tabOn_apply (w : E → ℝ) (L : Finset E) (k : Fin 15) :
    tabOn G w L t k = massOn G w L (Cl G t k) := by
  have e : (fun F => Full.bitsF G t F = st k) = Cl G t k := funext fun F => propext (bits_iff G t k F)
  rw [← e]
  exact tab_st (fun S => massOn G w L (fun F => Full.bitsF G t F = S)) k

/-- Connections of a union, seen on the terminals. -/
theorem conn_union (ht : Function.Injective t) {F₁ F₂ : Finset E}
    (hs : Glue.SharedEndpointsIn G (univ.image t) F₁ F₂)
    {a b : Fin 15} (h₁ : Cl G t a F₁) (h₂ : Cl G t b F₂) (i j : Fin 4) :
    Conn G (F₁ ∪ F₂) (t i) (t j) ↔ jn a b i j = true := by
  have key : ∀ x y : V, Glue.TerminalPieceConn G (univ.image t) F₁ F₂ x y →
      x = y ∨ ∃ i j, x = t i ∧ y = t j ∧ jn a b i j = true := by
    intro x y h
    induction h with
    | rel x y h =>
      obtain ⟨hx, hy, h⟩ := h
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hy
      exact Or.inr ⟨i, j, rfl, rfl, h.elim (fun h => jn_left _ _ _ _ ((h₁ i j).1 h))
        (fun h => jn_right _ _ _ _ ((h₂ i j).1 h))⟩
    | refl _ => exact Or.inl rfl
    | symm _ _ _ ih =>
      rcases ih with rfl | ⟨i, j, rfl, rfl, h⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨j, i, rfl, rfl, jn_symm _ _ _ _ h⟩
    | trans _ _ _ _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | ⟨i, j, rfl, rfl, h⟩
      · exact ih₂
      · rcases ih₂ with rfl | ⟨i', j', h', rfl, h''⟩
        · exact Or.inr ⟨i, j, rfl, rfl, h⟩
        · obtain rfl := ht h'
          exact Or.inr ⟨i, j', rfl, rfl, jn_trans _ _ _ _ _ h h''⟩
  constructor
  · intro h
    rw [Glue.conn_union_terminals_iff G hs (Finset.mem_image_of_mem t (Finset.mem_univ i))
      (Finset.mem_image_of_mem t (Finset.mem_univ j))] at h
    rcases key _ _ h with h | ⟨i', j', hi, hj, h⟩
    · obtain rfl := ht h; exact jn_refl _ _ _
    · obtain rfl := ht hi; obtain rfl := ht hj; exact h
  · intro h
    have st : ∀ x y, or2 a b x y = true → Conn G (F₁ ∪ F₂) (t x) (t y) := by
      intro x y h
      rcases (Bool.or_eq_true _ _).mp h with h | h
      · exact conn_mono G Finset.subset_union_left ((h₁ x y).2 h)
      · exact conn_mono G Finset.subset_union_right ((h₂ x y).2 h)
    obtain ⟨x, y, h1, h2, h3⟩ := jn_elim _ _ _ _ h
    exact conn_trans G (st _ _ h1) (conn_trans G (st _ _ h2) (st _ _ h3))

theorem Cl_empty (ht : Function.Injective t) : Cl G t 14 (∅ : Finset E) := by
  intro i j; rw [conn_empty_iff, cn_14]; exact ht.eq_iff

theorem forest_subset {F K : Finset E} (hsub : F ⊆ K) (hK : IsForest G K) : IsForest G F := by
  intro e he hbad
  apply hK e (hsub he)
  exact conn_mono G (fun f hf => Finset.mem_erase.mpr
    ⟨(Finset.mem_erase.mp hf).1, hsub (Finset.mem_erase.mp hf).2⟩) hbad

theorem eq_or_touched {F : Finset E} {x y : V} (h : Conn G F x y) :
    x = y ∨ (∃ e ∈ F, Glue.Endpoint G e x) ∧ (∃ e ∈ F, Glue.Endpoint G e y) := by
  induction h with
  | rel x y h =>
    obtain ⟨e, he, ⟨hs, hd⟩ | ⟨hs, hd⟩⟩ := h
    · exact Or.inr ⟨⟨e, he, Or.inl hs⟩, ⟨e, he, Or.inr hd⟩⟩
    · exact Or.inr ⟨⟨e, he, Or.inr hd⟩, ⟨e, he, Or.inl hs⟩⟩
  | refl _ => exact Or.inl rfl
  | symm _ _ _ ih => exact ih.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
  | trans _ _ _ _ _ h₁ h₂ =>
    rcases h₁ with rfl | ⟨hx, hy⟩
    · exact h₂
    rcases h₂ with rfl | ⟨_, hz⟩
    · exact Or.inr ⟨hx, hy⟩
    · exact Or.inr ⟨hx, hz⟩

/-- A block of the first piece that meets no terminal is not enlarged by the second piece. -/
theorem conn_union_of_free {T : Finset V} {F₁ F₂ : Finset E} {s : V}
    (hs : ∀ e ∈ F₁, ∀ f ∈ F₂, ∀ x, Glue.Endpoint G e x → Glue.Endpoint G f x → x ∈ T)
    (hs' : ∀ f ∈ F₂, Glue.Endpoint G f s → s ∈ T)
    (hfree : ∀ x ∈ T, ¬ Conn G F₁ s x) {y : V} (h : Conn G (F₁ ∪ F₂) s y) : Conn G F₁ s y := by
  have key : ∀ x y, Conn G (F₁ ∪ F₂) x y → (Conn G F₁ s x ↔ Conn G F₁ s y) := by
    intro x y h
    induction h with
    | rel x y h =>
      obtain ⟨e, he, hl⟩ := h
      rcases Finset.mem_union.1 he with he | he
      · have hc : Conn G F₁ x y := Relation.EqvGen.rel _ _ ⟨e, he, hl⟩
        exact ⟨fun h => conn_trans G h hc, fun h => conn_trans G h (conn_symm G hc)⟩
      · have ex : Glue.Endpoint G e x := by rcases hl with h | h; exacts [Or.inl h.1, Or.inr h.2]
        have ey : Glue.Endpoint G e y := by rcases hl with h | h; exacts [Or.inr h.2, Or.inl h.1]
        have no : ∀ z, Glue.Endpoint G e z → ¬ Conn G F₁ s z := by
          intro z hz hc
          rcases eq_or_touched G hc with rfl | ⟨_, f, hf, hfz⟩
          · exact hfree _ (hs' e he hz) hc
          · exact hfree _ (hs f hf e he z hfz hz) hc
        exact iff_of_false (no x ex) (no y ey)
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  exact (key _ _ h).1 (conn_refl G _ _)

/-- Two forests glued at the terminals form a forest exactly if their partitions join without a cycle. -/
theorem forest_union {F₂ : Finset E} (h2 : IsForest G F₂) {b : Fin 15} (c2 : Cl G t b F₂)
    (ht : Function.Injective t) (F₁ : Finset E) :
    ∀ a, Glue.SharedEndpointsIn G (univ.image t) F₁ F₂ → Disjoint F₁ F₂ → IsForest G F₁ → Cl G t a F₁ →
      (IsForest G (F₁ ∪ F₂) ↔ ok a b = true) := by
  induction F₁ using Finset.induction_on with
  | empty =>
    intro a _ _ _ c1
    obtain rfl := Cl_unique G t c1 (Cl_empty G t ht)
    rw [Finset.empty_union]; exact iff_of_true h2 (ok_empty b)
  | insert e F he ih =>
    intro a hs hd h1 c1
    obtain ⟨hF, hsd⟩ := (isForest_insert_iff G he).1 h1
    have heF2 : e ∉ F₂ := Finset.disjoint_left.1 hd (Finset.mem_insert_self e F)
    have hs0 : Glue.SharedEndpointsIn G (univ.image t) F F₂ :=
      fun e' he' => hs e' (Finset.mem_insert_of_mem he')
    have hd0 : Disjoint F F₂ := hd.mono_left (Finset.subset_insert e F)
    obtain ⟨a0, c0⟩ := Cl_exists G t F
    have heU : e ∉ F ∪ F₂ := fun h => (Finset.mem_union.1 h).elim he heF2
    rw [Finset.insert_union, isForest_insert_iff G heU, ih a0 hs0 hd0 hF c0]
    by_cases A : ∃ i j, Conn G F (t i) (G.src e) ∧ Conn G F (t j) (G.dst e)
    · obtain ⟨i, j, hi, hj⟩ := A
      have mo : ∀ {x y}, Conn G F x y → Conn G (F ∪ F₂) x y :=
        fun h => conn_mono G Finset.subset_union_left h
      have e1 : Conn G (F ∪ F₂) (G.src e) (G.dst e) ↔ jn a0 b i j = true := by
        rw [← conn_union G t ht hs0 c0 c2 i j]
        exact ⟨fun h => conn_trans G (mo hi) (conn_trans G h (conn_symm G (mo hj))),
          fun h => conn_trans G (conn_symm G (mo hi)) (conn_trans G h (mo hj))⟩
      have p1 : ∀ x, Conn G F x (G.src e) ↔ Conn G F x (t i) :=
        fun x => ⟨fun h => conn_trans G h (conn_symm G hi), fun h => conn_trans G h hi⟩
      have p2 : ∀ x, Conn G F x (G.dst e) ↔ Conn G F x (t j) :=
        fun x => ⟨fun h => conn_trans G h (conn_symm G hj), fun h => conn_trans G h hj⟩
      have hm : ∀ p q, cn a p q = mg a0 i j p q := by
        intro p q
        rw [Bool.eq_iff_iff, ← c1 p q, conn_insert_ends_iff, p1, p1, p2, p2, conn_comm G (x := t q),
          conn_comm G (x := t q), c0 p q, c0 p i, c0 j q, c0 p j, c0 i q]
        simp only [mg, Bool.or_eq_true, Bool.and_eq_true, or_assoc]
      have hn : cn a0 i j = false := by
        rw [← Bool.not_eq_true, ← c0 i j]
        exact fun h => hsd (conn_trans G (conn_symm G hi) (conn_trans G h hj))
      rw [e1, ok_step a0 i j a hm hn b]
      simp only [Bool.and_eq_true, Bool.not_eq_true']
      rw [Bool.not_eq_true]
    · have same : a = a0 := by
        refine Cl_unique G t c1 fun p q => ?_
        rw [conn_insert_ends_iff, ← c0 p q]
        constructor
        · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact h
          · exact (A ⟨p, q, h1, h2⟩).elim
          · exact (A ⟨q, p, h2, h1⟩).elim
        · exact Or.inl
      subst same
      refine and_iff_left ?_
      intro h
      by_cases B : ∃ i, Conn G F (t i) (G.src e)
      · obtain ⟨i, hi⟩ := B
        refine hsd (conn_symm G (conn_union_of_free G (T := univ.image t) hs0
          (fun f hf hfs => hs e (Finset.mem_insert_self _ _) f hf _ (Or.inr rfl) hfs) ?_ (conn_symm G h)))
        rintro x hx hc
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx
        exact A ⟨i, j, hi, conn_symm G hc⟩
      · refine hsd (conn_union_of_free G (T := univ.image t) hs0
          (fun f hf hfs => hs e (Finset.mem_insert_self _ _) f hf _ (Or.inl rfl) hfs) ?_ h)
        rintro x hx hc
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx
        exact B ⟨j, conn_symm G hc⟩

theorem swap4 {ι κ α β : Type*} [Fintype ι] [Fintype κ] (s : Finset α) (r : Finset β)
    (h : ι → κ → α → β → ℝ) :
    ∑ a, ∑ b, ∑ x ∈ s, ∑ y ∈ r, h a b x y = ∑ x ∈ s, ∑ y ∈ r, ∑ a, ∑ b, h a b x y :=
  calc _ = ∑ a, ∑ x ∈ s, ∑ b, ∑ y ∈ r, h a b x y := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x ∈ s, ∑ a, ∑ b, ∑ y ∈ r, h a b x y := Finset.sum_comm
    _ = ∑ x ∈ s, ∑ a, ∑ y ∈ r, ∑ b, h a b x y :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem massOn_empty (w : E → ℝ) (A : Finset E → Prop) :
    massOn G w ∅ A = if A ∅ then 1 else 0 := by
  have h : IsForest G (∅ : Finset E) := fun e he => absurd he (Finset.notMem_empty e)
  simp [massOn, h]

/-- Table of a single edge between two terminals. -/
theorem tabOn_single (ht : Function.Injective t) (w : E → ℝ) (e : E) {i j : Fin 4}
    (hi : t i = G.src e) (hj : t j = G.dst e) (k : Fin 15) :
    tabOn G w {e} t k = (if k = 14 then 1 else 0) + w e * (if k = ei i j then 1 else 0) := by
  have h14 : Cl G t k (∅ : Finset E) ↔ k = 14 :=
    ⟨fun h => Cl_unique G t h (Cl_empty G t ht), fun h => h ▸ Cl_empty G t ht⟩
  have hc : Cl G t (ei i j) (insert e ∅ : Finset E) := by
    intro p q
    have c0 := Cl_empty G t ht
    rw [ei_spec, conn_insert_ends_iff, ← hi, ← hj, conn_comm G (x := t q), conn_comm G (x := t q),
      c0 p q, c0 p i, c0 j q, c0 p j, c0 i q]
    simp only [mg, Bool.or_eq_true, Bool.and_eq_true, or_assoc]
  have h1 : (¬ Conn G ∅ (G.src e) (G.dst e) ∧ Cl G t k (insert e ∅ : Finset E)) ↔ k = ei i j := by
    rw [conn_empty_iff]
    exact ⟨fun h => Cl_unique G t h.2 hc, fun h => ⟨G.loopless e, h ▸ hc⟩⟩
  rw [tabOn_apply, ← Finset.insert_empty, massOn_insert G w ∅ e (Finset.notMem_empty e), massOn_empty,
    massOn_empty]
  simp only [h14, h1]

theorem tmul_one' (T : Tab) : tmul T one = T := by
  rw [tmul_eq]; funext k; fin_cases k <;> simp [one]

end GraphAux

open GraphAux

theorem tabOn_union_pf : tabOn_union_st.{u, v} := by
  intro V E _ G w t ht L₁ L₂ hd hs
  funext k
  rw [tmul_eq_sum, tabOn_apply]
  simp only [tabOn_apply]
  have e : ∀ a b : Fin 15, (if GraphAux.cf k a b = true then massOn G w L₁ (Cl G t a) * massOn G w L₂ (Cl G t b) else 0) =
      ∑ F₁ ∈ L₁.powerset, ∑ F₂ ∈ L₂.powerset, if GraphAux.cf k a b = true then
        (if IsForest G F₁ ∧ Cl G t a F₁ then ∏ e ∈ F₁, w e else 0) *
        (if IsForest G F₂ ∧ Cl G t b F₂ then ∏ e ∈ F₂, w e else 0) else 0 := by
    intro a b
    by_cases h : GraphAux.cf k a b = true
    · simp only [h, ite_true, massOn]; rw [Finset.sum_mul_sum]
    · simp only [h, ite_false, Finset.sum_const_zero, Bool.false_eq_true]
  simp only [e]
  rw [swap4, massOn, sum_powerset_union_split hd]
  refine Finset.sum_congr rfl fun F₁ hF₁ => Finset.sum_congr rfl fun F₂ hF₂ => ?_
  rw [Finset.mem_powerset] at hF₁ hF₂
  have hd' : Disjoint F₁ F₂ := hd.mono hF₁ hF₂
  have hs' : Glue.SharedEndpointsIn G (univ.image t) F₁ F₂ := fun e he f hf => hs e (hF₁ he) f (hF₂ hf)
  obtain ⟨a, ca⟩ := Cl_exists G t F₁
  obtain ⟨b, cb⟩ := Cl_exists G t F₂
  rw [Fintype.sum_eq_single a, Fintype.sum_eq_single b]
  · by_cases h1 : IsForest G F₁
    · by_cases h2 : IsForest G F₂
      · have hc : Cl G t k (F₁ ∪ F₂) ↔ ∀ i j, jn a b i j = cn k i j := by
          refine forall_congr' fun i => forall_congr' fun j => ?_
          rw [conn_union G t ht hs' ca cb]; exact Bool.eq_iff_iff.symm
        have hh : (IsForest G (F₁ ∪ F₂) ∧ Cl G t k (F₁ ∪ F₂)) ↔ GraphAux.cf k a b = true := by
          rw [forest_union G t h2 cb ht F₁ a hs' hd' h1 ca, hc, GraphAux.cf_iff]
        have g1 : (if IsForest G F₁ ∧ Cl G t a F₁ then ∏ e ∈ F₁, w e else 0) = ∏ e ∈ F₁, w e :=
          ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, ca⟩)
        have g2 : (if IsForest G F₂ ∧ Cl G t b F₂ then ∏ e ∈ F₂, w e else 0) = ∏ e ∈ F₂, w e :=
          ite_eq_left_of_eq_true _ _ (eq_true ⟨h2, cb⟩)
        rw [g1, g2, ← Finset.prod_union hd']
        exact if_congr hh rfl rfl
      · have : ¬ IsForest G (F₁ ∪ F₂) := fun h => h2 (forest_subset G Finset.subset_union_right h)
        simp [this, h2]
    · have : ¬ IsForest G (F₁ ∪ F₂) := fun h => h1 (forest_subset G Finset.subset_union_left h)
      simp [this, h1]
  · intro b' hb'
    have : ¬ Cl G t b' F₂ := fun h => hb' (Cl_unique G t h cb)
    simp [this]
  · intro a' ha'
    have : ¬ Cl G t a' F₁ := fun h => ha' (Cl_unique G t h ca)
    simp [this]

theorem tabOn_insert_pf : tabOn_insert_st.{u, v} := by
  intro V E _ G w t ht hw L e he hsrc hdst
  obtain ⟨i, _, hi⟩ := Finset.mem_image.1 hsrc
  obtain ⟨j, _, hj⟩ := Finset.mem_image.1 hdst
  have hij : i ≠ j := by rintro rfl; exact G.loopless e (hi.symm.trans hj)
  obtain ⟨p, hp⟩ := ei_ep i j hij
  refine ⟨fun q => if q = p then w e else 0, fun q => ?_, ?_⟩
  · dsimp only; split_ifs; exacts [hw e, le_refl _]
  · have hs : Glue.SharedEndpointsIn G (univ.image t) L {e} := by
      intro _ _ f hf x _ hx
      rw [Finset.mem_singleton.1 hf] at hx
      rcases hx with rfl | rfl
      · exact hsrc
      · exact hdst
    have h1 : tabOn G w {e} t = ad (fun q => if q = p then w e else 0) one := by
      funext k
      rw [tabOn_single G t ht w e hi hj k, hp]
      exact (ad_single p (w e) k).symm
    rw [Finset.insert_eq, Finset.union_comm, tabOn_union_pf G w t ht L {e}
      (Finset.disjoint_singleton_right.2 he) hs, h1, tmul_ad, tmul_one']

end Three
