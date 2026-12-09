import FractionalDeficit.ParityNonisomorphic
import FractionalDeficit.FiniteCoreData

open Matrix Finset

namespace FractionalDeficit.FiniteCore

variable {n m : ℕ}

private theorem checkRelabel_iff (f g : Fin n → Fin n → Bool) (p : Equiv.Perm (Fin n)) :
    RelabelCheck f g p = true ↔ ∀ i j, f i j = g (p i) (p j) := by
  simp [RelabelCheck,List.all_eq_true]

private theorem partition_sound (ls : List (Layout n)) (ns : List (Normalization n))
    {code : ℕ} (hv : verifyPartition n ls ns code = true) (hg : goodPartition n code = true) :
    ∃ l ∈ ls, ∃ p : Equiv.Perm (Fin n),
      ∀ i j, related code i j = related l.partition (p i) (p j) := by
  simp only [verifyPartition,hg,Bool.not_true,Bool.false_or,List.any_eq_true] at hv
  obtain ⟨⟨raw,k,swaps⟩,_,h⟩ := hv
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨rfl,h⟩ := h
  cases hk : ls[k]? with
  | none => simp [hk] at h
  | some l =>
    refine ⟨l,List.mem_of_getElem? hk,permutation swaps,?_⟩
    exact (checkRelabel_iff _ _ _).mp (by simpa [hk] using h)

private theorem graph_sound (l : Layout n) (a : ℕ) (hv : verifyGraph n l a = true)
    (he : equitable n l.partition a = true) :
    ∃ p : Equiv.Perm (Fin n), (∀ i, related l.partition i (p i) = true) ∧
      ∀ i j, edge a i j = edge (canonical l a) (p i) (p j) := by
  simp only [verifyGraph,he,Bool.not_true,Bool.false_or,List.any_eq_true] at hv
  obtain ⟨⟨raw,swaps⟩,_,h⟩ := hv
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨permutation swaps,by simpa [List.all_eq_true] using h.1.2,(checkRelabel_iff _ _ _).mp h.2⟩

private theorem good_of_setoid (s : Setoid (Fin n)) (r : ℕ)
    (hr : ∀ i j, related r i j = true ↔ s.r i j) (hn : ∀ i, ∃ j, i ≠ j ∧ s.r i j) :
    goodPartition n r = true := by
  simp only [goodPartition,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,List.mem_finRange,
    true_implies, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, bne_iff_ne, hr]
  exact ⟨by simpa only [true_and] using hn,fun i j k => by
    by_cases hi : s.r i j
    · by_cases hj : s.r j k
      · exact Or.inr (s.trans hi hj)
      · have hfalse : related r j k = false := Bool.eq_false_iff.mpr (fun h => hj ((hr j k).mp h))
        exact Or.inl (by simp [hfalse])
    · left
      have hfalse : related r i j = false := Bool.eq_false_iff.mpr (fun h => hi ((hr i j).mp h))
      simp [hfalse]⟩

private theorem sum_filter_list {α : Type*} (l : List α) (p : α → Bool) :
    ((l.filter p).length : ℝ) = (l.map fun x => if p x then (1 : ℝ) else 0).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases hx : p x <;> simp [List.filter_cons,hx,ih,add_comm]

private theorem sum_finRange (f : Fin n → ℝ) :
    ((List.finRange n).map f).sum = ∑ i, f i := by
  rw [← List.sum_toFinset _ (List.nodup_finRange n), List.toFinset_finRange]

private theorem countInto_real (part a : ℕ) (c i : Fin n) :
    (countInto part a c i : ℝ) =
      ∑ j, if related part c j then (if edge a i j then 1 else 0) else 0 := by
  rw [countInto,sum_filter_list,sum_finRange]
  apply sum_congr rfl
  intro j _
  cases related part c j <;> cases edge a i j <;> rfl

private theorem triangleCount_real (a : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (ha : ∀ i j, (if edge a i j then (1 : ℝ) else 0) = A i j) :
    (triangleCount n a : ℝ) = trace (A^3) := by
  have cube : A^3 = A*A*A := by simpa only [pow_two] using pow_succ A 2
  simp only [triangleCount,Nat.cast_list_sum,List.map_map,Function.comp_def,sum_filter_list,sum_finRange]
  rw [cube]
  simp only [trace,Matrix.diag,Matrix.mul_apply,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  rw [← ha i k,← ha k j,← ha j i]
  cases edge a i k <;> cases edge a k j <;> cases edge a j i <;> norm_num

private theorem canonical_eq (l : Layout n) {a b : ℕ} (h : signature n l.partition a = signature n l.partition b) :
    canonical l a = canonical l b := by simp [canonical,h]

private theorem edge_widen (x : BitVec m) (hm : m ≤ 15) (i j : Fin n) :
    edge x.toNat i j = Local.edge x i j := by
  have ht : x.toNat < 2^15 := x.isLt.trans_le (Nat.pow_le_pow_right (by decide) hm)
  simp only [edge,Local.edge,← BitVec.testBit_toNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ht]

private def Encoding (n bound : ℕ) : Prop :=
  ∀ A : Matrix (Fin n) (Fin n) ℝ, A.IsAdjMatrix →
    ∃ a : Fin bound, ∀ i j, (if edge a.val i j then (1 : ℝ) else 0) = A i j

private theorem encode4 : Encoding 4 64 := fun A h =>
  ⟨⟨(Local.graphCode 4 A).toNat,(Local.graphCode 4 A).isLt⟩,
    fun i j => (edge_widen (Local.graphCode 4 A) (by decide : 6 ≤ 15) i j) ▸ Local.encode4 A h i j⟩

private theorem encode5 : Encoding 5 1024 := fun A h =>
  ⟨⟨(Local.graphCode 5 A).toNat,(Local.graphCode 5 A).isLt⟩,
    fun i j => (edge_widen (Local.graphCode 5 A) (by decide : 10 ≤ 15) i j) ▸ Local.encode5 A h i j⟩

private theorem encode6 : Encoding 6 32768 := fun A h =>
  ⟨⟨(Local.graphCode 6 A).toNat,(Local.graphCode 6 A).isLt⟩,
    fun i j => (edge_widen (Local.graphCode 6 A) (by decide : 15 ≤ 15) i j) ▸ Local.encode6 A h i j⟩

private theorem setoid_encoding {bound : ℕ} (enc : Encoding n bound) (s : Setoid (Fin n)) :
    ∃ code : Fin bound, ∀ i j, related code.val i j = true ↔ s.r i j := by
  classical
  let A : Matrix (Fin n) (Fin n) ℝ := fun i j => if i ≠ j ∧ s.r i j then 1 else 0
  have ha : A.IsAdjMatrix := by
    refine ⟨fun i j => ?_,Matrix.ext (fun i j => ?_),fun i => by simp [A]⟩
    · by_cases h : i ≠ j ∧ s.r i j <;> simp [A,h]
    · have h : (j ≠ i ∧ s.r j i) ↔ (i ≠ j ∧ s.r i j) :=
        ⟨fun ⟨h₁,h₂⟩ => ⟨h₁.symm,s.symm h₂⟩,fun ⟨h₁,h₂⟩ => ⟨h₁.symm,s.symm h₂⟩⟩
      simp [A,h]
  obtain ⟨a,ha⟩ := enc A ha
  refine ⟨a,fun i j => ?_⟩
  by_cases hij : i = j
  · subst j
    simp [related]
    exact s.refl i
  simp only [related,beq_iff_eq,hij,or_false,Bool.or_eq_true,false_or]
  have h := ha i j
  by_cases hr : s.r i j <;> cases he : edge a.val i j <;> simp_all [A]

universe u v
variable {V : Type u} {W : Type v} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
private theorem reindex_adjacency (M : Matrix V V ℝ) (hM : M.IsAdjMatrix) (f : W ↪ V) :
    (M.submatrix f f).IsAdjMatrix := by
  exact ⟨fun i j => hM.zero_or_one (f i) (f j),
    Matrix.ext fun i j => hM.symm.apply (f i) (f j),
    fun i => hM.apply_diag (f i)⟩

omit [DecidableEq V] [DecidableEq W] in
private theorem reindex_classWeight (s : Setoid V) (M : Matrix V V ℝ) (e : W ≃ V) (c i : W) :
    classNeighborWeight (s.comap e) (M.submatrix e e) c i = classNeighborWeight s M (e c) (e i) := by
  classical
  simp only [classNeighborWeight,sum_filter,Setoid.comap,submatrix_apply]
  exact Equiv.sum_comp e (fun j => if s.r (e c) j then M (e i) j else 0)

private theorem rigidity_reindex (e : W ≃ V) (h : SmallCoreTriangleRigidity W) :
    SmallCoreTriangleRigidity V := by
  intro s A B hn hnonsing ha hb he ht
  have hn' : Fintype.card W ≤ 6 := (Fintype.card_congr e).le.trans hn
  have hrs (i : W) : ∃ j, i ≠ j ∧ (s.comap e).r i j := by
    obtain ⟨j,hij,hj⟩ := hnonsing (e i)
    refine ⟨e.symm j,fun h => hij (by rw [h,e.apply_symm_apply]),?_⟩
    change s.r (e i) (e (e.symm j))
    rwa [e.apply_symm_apply]
  obtain ⟨p,hp,hp'⟩ := h (s.comap e) (A.submatrix e e) (B.submatrix e e) hn' hrs
    (reindex_adjacency A ha e.toEmbedding) (reindex_adjacency B hb e.toEmbedding)
    (fun c i j hij => by rw [reindex_classWeight,reindex_classWeight]; exact he _ _ _ hij)
    (by rw [trace_cube_submatrix_equiv,trace_cube_submatrix_equiv,ht])
  refine ⟨(e.symm.trans p).trans e,fun i => ?_,fun i j => ?_⟩
  · have h' := hp (e.symm i)
    change s.r (e (e.symm i)) (e (p (e.symm i))) at h'
    simpa only [e.apply_symm_apply] using h'
  · have h' := hp' (e.symm i) (e.symm j)
    change A (e (e.symm i)) (e (e.symm j)) = B (e (p (e.symm i))) (e (p (e.symm j))) at h'
    simpa only [e.apply_symm_apply] using h'

private theorem finite_rigidity {bound : ℕ} (ls : List (Layout n)) (ns : List (Normalization n))
    (enc : Encoding n bound) (norm : ∀ x : Fin bound, verifyPartition n ls ns x.val = true)
    (graphs : ∀ l ∈ ls, ∀ x : Fin bound, verifyGraph n l x.val = true) :
    SmallCoreTriangleRigidity (Fin n) := by
  classical
  intro s A B _ hn ha hb hcnt ht
  obtain ⟨r,hr⟩ := setoid_encoding enc s
  obtain ⟨l,hl,p,hp⟩ := partition_sound ls ns (norm r) (good_of_setoid s r.val hr hn)
  let S := s.comap p.symm
  let C := A.submatrix p.symm p.symm
  let E := B.submatrix p.symm p.symm
  have hs (i j : Fin n) : related l.partition i j = true ↔ S.r i j := by
    have h := hp (p.symm i) (p.symm j)
    rw [p.apply_symm_apply,p.apply_symm_apply] at h
    rw [← h,hr]
    rfl
  have hc (c i j : Fin n) (h : S.r i j) :
      classNeighborWeight S C c i = classNeighborWeight S E c j := by
    rw [reindex_classWeight,reindex_classWeight]
    exact hcnt _ _ _ h
  obtain ⟨a,ha'⟩ := enc C (reindex_adjacency A ha p.symm.toEmbedding)
  obtain ⟨b,hb'⟩ := enc E (reindex_adjacency B hb p.symm.toEmbedding)
  have hcount (M : Matrix (Fin n) (Fin n) ℝ) (a : ℕ)
      (h : ∀ i j, (if edge a i j then (1 : ℝ) else 0) = M i j) (c i : Fin n) :
      (countInto l.partition a c i : ℝ) = classNeighborWeight S M c i := by
    simp [countInto_real,h,classNeighborWeight,sum_filter,hs]
  have hcount_eq (c i j : Fin n) (hij : S.r i j) :
      countInto l.partition a.val c i = countInto l.partition b.val c j := by
    exact_mod_cast ((hcount C a.val ha' c i).trans ((hc c i j hij).trans (hcount E b.val hb' c j).symm))
  have heqA : equitable n l.partition a.val = true := by
    simp only [equitable,List.all_eq_true,List.mem_finRange,true_implies,Bool.or_eq_true,beq_iff_eq]
    intro c i j
    by_cases h : S.r i j
    · exact Or.inr ((hcount_eq c i j h).trans (hcount_eq c j j (S.refl j)).symm)
    · left
      simp [Bool.not_eq_true', Bool.eq_false_iff, hs, h]
  have heqB : equitable n l.partition b.val = true := by
    simp only [equitable,List.all_eq_true,List.mem_finRange,true_implies,Bool.or_eq_true,beq_iff_eq]
    intro c i j
    by_cases h : S.r i j
    · exact Or.inr ((hcount_eq c i i (S.refl i)).symm.trans (hcount_eq c i j h))
    · left
      simp [Bool.not_eq_true', Bool.eq_false_iff, hs, h]
  have hsig : signature n l.partition a.val = signature n l.partition b.val := by
    unfold signature
    congr 1
    · have h : (triangleCount n a.val : ℝ) = triangleCount n b.val := by
        rw [triangleCount_real _ _ ha',triangleCount_real _ _ hb',
          trace_cube_submatrix_equiv,trace_cube_submatrix_equiv,ht]
      exact_mod_cast h
    · apply congrArg List.flatten
      apply List.map_congr_left
      intro c _
      apply List.map_congr_left
      intro i _
      exact hcount_eq c i i (S.refl i)
  obtain ⟨qa,hqa,haMap⟩ := graph_sound l a.val (graphs l hl a) heqA
  obtain ⟨qb,hqb,hbMap⟩ := graph_sound l b.val (graphs l hl b) heqB
  let q := qa.trans qb.symm
  have hq (i : Fin n) : S.r i (q i) := by
    have hq₁ := (hs _ _).mp (hqa i)
    have hq₂ := (hs _ _).mp (hqb (q i))
    simp only [q,Equiv.trans_apply,Equiv.apply_symm_apply] at hq₂
    exact S.trans hq₁ (S.symm hq₂)
  have hq' : Relabels C E q := by
    intro i j
    rw [← ha',← hb',haMap,hbMap,canonical_eq l hsig]
    simp [q]
  refine ⟨(p.trans q).trans p.symm,fun i => ?_,fun i j => ?_⟩
  · have h := hq (p i)
    change s.r (p.symm (p i)) (p.symm (q (p i))) at h
    simpa only [p.symm_apply_apply] using h
  · have h := hq' (p i) (p j)
    change A (p.symm (p i)) (p.symm (p j)) = B (p.symm (q (p i))) (p.symm (q (p j))) at h
    simpa only [p.symm_apply_apply] using h

private theorem rigidity_card_le_three (hc : Fintype.card V ≤ 3) :
    SmallCoreTriangleRigidity V := by
  classical
  intro s A B _ hnon ha hb he _
  have hall (i j : V) : s.r i j := by
    by_contra hij
    obtain ⟨i',hii',hi'⟩ := hnon i
    obtain ⟨j',hjj',hj'⟩ := hnon j
    have hcross {x y : V} (hx : s.r i x) (hy : s.r j y) : x ≠ y := by
      rintro rfl
      exact hij (s.trans hx (s.symm hy))
    have h₁ := hcross (s.refl i) (s.refl j)
    have h₂ := hcross (s.refl i) hj'
    have h₃ := hcross hi' (s.refl j)
    have h₄ := hcross hi' hj'
    have hcard : ({i,i',j,j'} : Finset V).card = 4 := by
      simp [card_insert_of_not_mem,hii',hjj',h₁,h₂,h₃,h₄]
    have hbound := card_le_univ (s := ({i,i',j,j'} : Finset V))
    omega
  have hdeg (i : V) : degree A i = degree B i := by
    have hf : (univ : Finset V).filter (s.r i) = univ :=
      filter_true_of_mem (fun j _ => hall i j)
    simpa only [classNeighborWeight,degree,hf] using he i i i (s.refl i)
  have heq : A = B := by
    by_contra hne
    have h : 4 ≤ (active A B).card := active_card_ge_four ha hb hdeg hne
    have hbound := card_le_univ (s := active A B)
    omega
  exact ⟨Equiv.refl _,fun i => s.refl i,fun i j => congrFun (congrFun heq i) j⟩

private theorem rigidity_four : SmallCoreTriangleRigidity (Fin 4) := by
  apply finite_rigidity layouts4 normalizations4 encode4 partition4_check
  intro l hl
  simp only [layouts4,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl
  · exact graph4_0_check
  · exact graph4_1_check

private theorem rigidity_five : SmallCoreTriangleRigidity (Fin 5) := by
  apply finite_rigidity layouts5 normalizations5 encode5 partition5_check
  intro l hl
  simp only [layouts5,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl
  · exact graph5_0_check
  · exact graph5_1_check

private theorem rigidity_six : SmallCoreTriangleRigidity (Fin 6) := by
  apply finite_rigidity layouts6 normalizations6 encode6 partition6_check
  intro l hl
  simp only [layouts6,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · exact graph6_0_check
  · exact graph6_1_check
  · exact graph6_2_check
  · exact graph6_3_check

/-- Equitable cores on at most six vertices with identical cube traces
have a class-preserving isomorphism. -/
theorem small_core_triangle_rigidity (V : Type u) [Fintype V] [DecidableEq V] :
    SmallCoreTriangleRigidity V := by
  intro s A B hn
  have h : SmallCoreTriangleRigidity V := by
    by_cases hs : Fintype.card V ≤ 3
    · exact rigidity_card_le_three hs
    have hcard : Fintype.card V = 4 ∨ Fintype.card V = 5 ∨ Fintype.card V = 6 := by omega
    rcases hcard with h | h | h
    · exact rigidity_reindex (Fintype.equivFinOfCardEq h).symm rigidity_four
    · exact rigidity_reindex (Fintype.equivFinOfCardEq h).symm rigidity_five
    · exact rigidity_reindex (Fintype.equivFinOfCardEq h).symm rigidity_six
  exact h s A B hn

end FractionalDeficit.FiniteCore

namespace FractionalDeficit

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A B X : Matrix V V ℝ}

/-- Among feasible maps between nonisomorphic simple graphs, deficit three is
equivalent to the opposite-parity configuration. -/
theorem equality_classification (ha : A.IsAdjMatrix) (hb : B.IsAdjMatrix)
    (hn : ¬ Isomorphic A B) (hx : Feasible A B X) :
    deficit X = 3 ↔ OppositeParityConfiguration A B X :=
  equality_classification_of_small_cores FiniteCore.small_core_triangle_rigidity ha hb hn hx

theorem simpleGraph_equality_classification (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hn : ¬ Nonempty (G ≃g H))
    (hx : Feasible (G.adjMatrix ℝ) (H.adjMatrix ℝ) X) :
    deficit X = 3 ↔ OppositeParityConfiguration (G.adjMatrix ℝ) (H.adjMatrix ℝ) X :=
  equality_classification (G.isAdjMatrix_adjMatrix ℝ) (H.isAdjMatrix_adjMatrix ℝ)
    (fun h => hn (graphIso_iff.mp h)) hx

/-- Every classified configuration of adjacency matrices is itself feasible,
nonisomorphic, and has deficit three. -/
theorem oppositeParity_iff (ha : A.IsAdjMatrix) (hb : B.IsAdjMatrix) :
    OppositeParityConfiguration A B X ↔ ¬ Isomorphic A B ∧ Feasible A B X ∧ deficit X = 3 := by
  refine ⟨fun h => ⟨oppositeParity_nonisomorphic ha hb h,oppositeParity_feasible h,oppositeParity_deficit h⟩,?_⟩
  rintro ⟨hn,hx,he⟩
  exact (equality_classification ha hb hn hx).mp he

end FractionalDeficit
