import FractionalDeficit.UniformClasses

open Matrix Finset

namespace FractionalDeficit

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A B X : Matrix V V ℝ}

omit [DecidableEq V] in
private theorem supportClass_self (i : V) : i ∈ supportClass X i :=
  (mem_supportClass i i).mpr (.refl _)

private theorem neighbor_sum_eq (ha : A.IsAdjMatrix) (hb : B.IsAdjMatrix)
    (hx : Feasible A B X) (hd : ∀ i, 0 < X i i)
    {c : Finset V} (hc : c ∈ supportClasses X) {i j : V} (hij : SupportRelated X i j) :
    ∑ k ∈ c, A i k = ∑ k ∈ c, B j k := by
  obtain ⟨k,_,rfl⟩ := mem_image.mp hc
  exact support_class_counts ha hb hx hd k i j hij

private theorem pure_of_support_size_one (hx : X ∈ doublyStochastic ℝ V) {i : V}
    (hs : (supportClass X i).card = 1) : X i i = 1 := by
  classical
  obtain ⟨j,hj⟩ := card_eq_one.mp hs
  have hi := supportClass_self (X := X) i
  rw [hj,mem_singleton] at hi
  have he (k : V) (hk : k ≠ i) : X i k = 0 := by
    apply le_antisymm _ (nonneg_of_mem_doublyStochastic hx)
    by_contra! hp
    have hr := (mem_supportClass i k).mpr (.rel _ _ hp)
    rw [hj,mem_singleton] at hr
    exact hk (hr.trans hi.symm)
  rw [← sum_row_of_mem_doublyStochastic hx i, ← sum_erase_add univ _ (mem_univ i)]
  have hz : ∑ k ∈ univ.erase i, X i k = 0 :=
    sum_eq_zero (fun k hk => he k (ne_of_mem_erase hk))
  rw [hz,zero_add]

private theorem small_internal_agree (ha : A.IsAdjMatrix) (hb : B.IsAdjMatrix)
    (hx : Feasible A B X) (hd : ∀ i, 0 < X i i) (c : Finset V)
    (hc : c ∈ supportClasses X) (hs : c.card ≤ 3) {i j : V} (hi : i ∈ c) (hj : j ∈ c) :
    A i j = B i j := by
  classical
  let A' : Matrix c c ℝ := A.submatrix Subtype.val Subtype.val
  let B' : Matrix c c ℝ := B.submatrix Subtype.val Subtype.val
  have adj (M : Matrix V V ℝ) (hM : M.IsAdjMatrix) :
      (M.submatrix (Subtype.val : c → V) Subtype.val).IsAdjMatrix :=
    ⟨fun i j => hM.zero_or_one _ _, ext fun i j => hM.symm.apply _ _, fun i => hM.apply_diag _⟩
  have hdeg (i : c) : degree A' i = degree B' i := by
    unfold degree A' B'
    simp only [submatrix_apply]
    rw [← sum_subtype c (fun _ => Iff.rfl) (A i.val),
      ← sum_subtype c (fun _ => Iff.rfl) (B i.val)]
    exact neighbor_sum_eq ha hb hx hd hc (.refl _)
  have hmat : A' = B' := by
    by_contra hn
    have h : 4 ≤ (active A' B').card := active_card_ge_four (adj A ha) (adj B hb) hdeg hn
    have hh := (card_le_univ (s := active A' B')).trans (show Fintype.card c ≤ 3 by simpa using hs)
    omega
  exact congrFun (congrFun hmat ⟨i,hi⟩) ⟨j,hj⟩

omit [Fintype V] [DecidableEq V] in
private theorem neighbor_count (ha : A.IsAdjMatrix) (i : V) (c : Finset V) :
    ∑ j ∈ c, A i j = ((c.filter (fun j => A i j = 1)).card : ℝ) := by
  classical
  rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
  apply sum_congr rfl
  intro j _
  rcases ha.zero_or_one i j with h | h <;> simp [h]

private theorem agree_between_two_three (ha : A.IsAdjMatrix) (hb : B.IsAdjMatrix)
    (hx : Feasible A B X) (hd : ∀ i, 0 < X i i) (c d : Finset V)
    (hc : c ∈ supportClasses X) (hd' : d ∈ supportClasses X)
    (hc₂ : c.card = 2) (hd₃ : d.card = 3) {i j : V} (hi : i ∈ c) (hj : j ∈ d) :
    A i j = B i j := by
  classical
  let n := (d.filter (fun k => A i k = 1)).card
  let m := (c.filter (fun k => A j k = 1)).card
  have hrow (u : V) (hu : u ∈ c) : ∑ v ∈ d, A u v = n := by
    have he : SupportRelated X u i := (supportClass_eq_iff u i).mp (by
      rw [← supportClass_fiber _ hc] at hu hi
      exact ((mem_filter.mp hu).2).trans ((mem_filter.mp hi).2).symm)
    rw [neighbor_sum_eq ha hb hx hd hd' he, ← neighbor_sum_eq ha hb hx hd hd' (.refl i)]
    exact neighbor_count ha i d
  have hcol (v : V) (hv : v ∈ d) : ∑ u ∈ c, A u v = m := by
    have he : SupportRelated X v j := (supportClass_eq_iff v j).mp (by
      rw [← supportClass_fiber _ hd'] at hv hj
      exact ((mem_filter.mp hv).2).trans ((mem_filter.mp hj).2).symm)
    simp_rw [ha.symm.apply v _]
    rw [neighbor_sum_eq ha hb hx hd hc he, ← neighbor_sum_eq ha hb hx hd hc (.refl j)]
    exact neighbor_count ha j c
  have htot : (2 : ℝ) * n = 3 * m := calc
    _ = ∑ u ∈ c, ∑ v ∈ d, A u v := by
      rw [sum_congr rfl hrow,sum_const,nsmul_eq_mul,hc₂]
      norm_num
    _ = ∑ v ∈ d, ∑ u ∈ c, A u v := sum_comm
    _ = _ := by
      rw [sum_congr rfl hcol,sum_const,nsmul_eq_mul,hd₃]
      norm_num
  have hin : 2 * n = 3 * m := by exact_mod_cast htot
  have hn : n ≤ 3 := (card_filter_le _ _).trans hd₃.le
  have hm : m ≤ 2 := (card_filter_le _ _).trans hc₂.le
  have hnv : n = 0 ∨ n = d.card := by omega
  have hbrow := (neighbor_sum_eq ha hb hx hd hd' (.refl i)).symm.trans (hrow i hi)
  have hentry (M : Matrix V V ℝ) (hM : M.IsAdjMatrix) (hMrow : ∑ k ∈ d, M i k = n) :
      M i j = if n = 0 then 0 else 1 := by
    rcases hnv with hz | hf
    · have hs : ∑ k ∈ d, M i k = 0 := by simpa [hz] using hMrow
      rw [if_pos hz]
      have hn (k : V) : 0 ≤ M i k := by
        rcases hM.zero_or_one i k with h | h <;> norm_num [h]
      exact (sum_eq_zero_iff_of_nonneg (fun k _ => hn k)).mp hs j hj
    · have hnz : n ≠ 0 := by omega
      rw [if_neg hnz, ← sub_eq_zero]
      have hs : ∑ k ∈ d, (1 - M i k) = 0 := by
        simp [sum_sub_distrib,hMrow,hf]
      have hn (k : V) : 0 ≤ 1 - M i k := by
        rcases hM.zero_or_one i k with h | h <;> norm_num [h]
      exact neg_eq_zero.mp (by rw [neg_sub]; exact
        (sum_eq_zero_iff_of_nonneg (fun k _ => hn k)).mp hs j hj)
  exact (hentry A ha (hrow i hi)).trans (hentry B hb hbrow).symm

/-- A two-vertex class and a three-vertex class cannot give a nonisomorphic
aligned pair. Their internal blocks and the bipartite block are determined by
the common class counts. -/
theorem isomorphic_of_support_sizes_three_two (ha : A.IsAdjMatrix) (hb : B.IsAdjMatrix)
    (hx : Feasible A B X) (hd : ∀ i, 0 < X i i)
    (hs : nonsingletonSupportSizes X = {3,2}) : Isomorphic A B := by
  classical
  let C := (supportClasses X).filter (fun c => 1 < c.card)
  have hnodup : (C.val.map Finset.card).Nodup := by
    change (nonsingletonSupportSizes X).Nodup
    rw [hs]
    decide
  have hm (c : Finset V) (hc : c ∈ C) : c.card = 2 ∨ c.card = 3 := by
    have h : c.card ∈ nonsingletonSupportSizes X := Multiset.mem_map.mpr ⟨c,hc,rfl⟩
    simpa [hs,or_comm] using h
  have hmem (i : MixedVertices X) : supportClass X i.val ∈ C := by
    have hc : supportClass X i.val ∈ supportClasses X := mem_image_of_mem _ (mem_univ i.val)
    have hp := card_pos.mpr (supportClass_nonempty _ hc)
    refine mem_filter.mpr ⟨hc, ?_⟩
    by_contra! hle
    exact i.property (pure_of_support_size_one hx.1 (by omega))
  apply support_class_extension ha hb hx hd (Equiv.refl _) (fun _ => .refl _)
  intro i j
  change A i.val j.val = B i.val j.val
  let c := supportClass X i.val
  let d := supportClass X j.val
  have hc : c ∈ C := hmem i
  have hd₀ : d ∈ C := hmem j
  have hi : i.val ∈ c := supportClass_self _
  have hj : j.val ∈ d := supportClass_self _
  by_cases he : c = d
  · exact small_internal_agree ha hb hx hd c (mem_filter.mp hc).1
      (by rcases hm c hc with h | h <;> omega) hi (he.symm ▸ hj)
  have hdiff : c.card ≠ d.card := fun h => he (Multiset.inj_on_of_nodup_map hnodup c hc d hd₀ h)
  rcases hm c hc with h₂ | h₃
  · have h₃ : d.card = 3 := by rcases hm d hd₀ with h | h <;> omega
    exact agree_between_two_three ha hb hx hd c d (mem_filter.mp hc).1 (mem_filter.mp hd₀).1 h₂ h₃ hi hj
  · have h₂ : d.card = 2 := by rcases hm d hd₀ with h | h <;> omega
    rw [ha.symm.apply j.val i.val,hb.symm.apply j.val i.val]
    exact agree_between_two_three ha hb hx hd d c (mem_filter.mp hd₀).1 (mem_filter.mp hc).1 h₂ h₃ hj hi

private theorem four_vertex_iso {W : Type*} [Fintype W] [DecidableEq W]
    {C E : Matrix W W ℝ} (hc : C.IsAdjMatrix) (he : E.IsAdjMatrix)
    (hcard : Fintype.card W = 4) (hd : ∀ i, degree C i = degree E i) :
    Isomorphic C E := by
  classical
  by_cases heq : C = E
  · exact ⟨Equiv.refl _,fun i j => congrFun (congrFun heq i) j⟩
  let q : W ≃ Fin 4 := Fintype.equivFinOfCardEq hcard
  let C' := C.submatrix q.symm q.symm
  let E' := E.submatrix q.symm q.symm
  have adj (M : Matrix W W ℝ) (hM : M.IsAdjMatrix) :
      (M.submatrix q.symm q.symm).IsAdjMatrix :=
    ⟨fun i j => hM.zero_or_one _ _,ext fun i j => hM.symm.apply _ _,fun i => hM.apply_diag _⟩
  have hne : C' ≠ E' := by
    intro h
    apply heq
    ext i j
    have h' := congrFun (congrFun h (q i)) (q j)
    simpa [C',E'] using h'
  have hdeg (i : Fin 4) : degree C' i = degree E' i := by
    unfold degree
    exact (Equiv.sum_comp q.symm (C (q.symm i))).trans
      ((hd (q.symm i)).trans (Equiv.sum_comp q.symm (E (q.symm i))).symm)
  have hact : 4 ≤ (active C' E').card := active_card_ge_four (adj C hc) (adj E he) hdeg hne
  have hall : active C' E' = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    simpa using hact
  let a : BitVec 6 := Local.graphCode 4 C'
  let b : BitVec 6 := Local.graphCode 4 E'
  have ea := Local.encode4 C' (adj C hc)
  have eb := Local.encode4 E' (adj E he)
  have hbal : Local.balancedActive4 a b := by
    constructor
    · intro i
      apply Local.equal_tally
      simpa only [a,b,ea,eb] using hdeg i
    · intro i
      have hi : i ∈ active C' E' := hall.symm ▸ mem_univ i
      obtain ⟨j,hj⟩ := (mem_filter.mp hi).2
      exact (Local.rowDiff_iff a b i).mpr ⟨j,fun h => hj (by rw [← ea,← eb,h])⟩
  have hswap : ∃ j : Fin 4, Local.squareSwap a b j := by
    rcases Local.square_swap_exists a b hbal with h | h | h
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
  obtain ⟨j,hj⟩ := hswap
  refine ⟨(q.trans (Equiv.swap 0 j)).trans q.symm,fun i k => ?_⟩
  have h : C' (q i) (q k) = E' (Equiv.swap 0 j (q i)) (Equiv.swap 0 j (q k)) := by
    rw [← ea,← eb,hj.2.2]
  change C i k = E (q.symm (Equiv.swap 0 j (q i))) (q.symm (Equiv.swap 0 j (q k)))
  simpa [C',E'] using h

/-- A lone size-four support class cannot give a nonisomorphic aligned pair.
Its internal adjacency matrices differ by a relabeling within that class. -/
theorem isomorphic_of_support_sizes_four (ha : A.IsAdjMatrix) (hb : B.IsAdjMatrix)
    (hx : Feasible A B X) (hd : ∀ i, 0 < X i i)
    (hs : nonsingletonSupportSizes X = {4}) : Isomorphic A B := by
  classical
  let C := (supportClasses X).filter (fun c => 1 < c.card)
  have hC : C.card = 1 := by
    have h := congrArg Multiset.card hs
    simpa [nonsingletonSupportSizes,C] using h
  obtain ⟨c,hc⟩ := card_eq_one.mp hC
  have hmem : c ∈ C := hc.symm ▸ mem_singleton_self c
  have hcclass : c ∈ supportClasses X := (mem_filter.mp hmem).1
  have hc₄ : c.card = 4 := by
    have h : c.card ∈ nonsingletonSupportSizes X := Multiset.mem_map.mpr ⟨c,hmem,rfl⟩
    simpa [hs] using h
  have hfiber (i : V) (hi : i ∈ c) : supportClass X i = c := by
    have h : i ∈ univ.filter (fun i => supportClass X i = c) := (supportClass_fiber c hcclass).symm ▸ hi
    exact (mem_filter.mp h).2
  have hm (i : V) : X i i ≠ 1 ↔ i ∈ c := by
    constructor
    · intro hi
      have hu : supportClass X i ∈ supportClasses X := mem_image_of_mem _ (mem_univ i)
      have hp := card_pos.mpr (supportClass_nonempty _ hu)
      have hlarge : 1 < (supportClass X i).card := by
        by_contra! hle
        exact hi (pure_of_support_size_one hx.1 (by omega))
      have hh : supportClass X i ∈ C := mem_filter.mpr ⟨hu,hlarge⟩
      rw [hc,mem_singleton] at hh
      exact hh ▸ supportClass_self i
    · intro hi hp
      have hh := pure_support_class hx.1 hp
      rw [hfiber i hi] at hh
      simp [hh] at hc₄
  let e : MixedVertices X ≃ c := Equiv.subtypeEquivRight hm
  have hcard : Fintype.card (MixedVertices X) = 4 := by
    rw [Fintype.card_congr e]
    simpa using hc₄
  have hdeg (i : MixedVertices X) :
      degree (mixedRestriction X A) i = degree (mixedRestriction X B) i := by
    unfold degree mixedRestriction
    rw [← Equiv.sum_comp e.symm (fun k : MixedVertices X => A i.val k.val),
      ← Equiv.sum_comp e.symm (fun k : MixedVertices X => B i.val k.val)]
    change ∑ k : c, A i.val k.val = ∑ k : c, B i.val k.val
    rw [← sum_subtype c (fun _ => Iff.rfl) (A i.val),
      ← sum_subtype c (fun _ => Iff.rfl) (B i.val)]
    exact neighbor_sum_eq ha hb hx hd hcclass (.refl _)
  obtain ⟨p,hp⟩ := four_vertex_iso (mixedRestriction_adjacency X ha) (mixedRestriction_adjacency X hb) hcard hdeg
  refine support_class_extension ha hb hx hd p (fun i => ?_) hp
  apply (supportClass_eq_iff i.val (p i).val).mp
  exact (hfiber _ ((hm _).mp i.property)).trans (hfiber _ ((hm _).mp (p i).property)).symm

/-- An aligned deficit-three nonisomorphic pair with different cube traces has
the full opposite-parity configuration. -/
private theorem oppositeParity_of_aligned_cube_traces (ha : A.IsAdjMatrix) (hb : B.IsAdjMatrix)
    (hn : ¬ Isomorphic A B) (hx : Feasible A B X) (hd : ∀ i, 0 < X i i)
    (he : deficit X = 3) (ht : trace (A^3) ≠ trace (B^3)) :
    OppositeParityConfiguration A B X := by
  have h := extremizer_uniform_of_distinct_cube_traces ha hb hx hd he ht
  rcases supportSizes_of_uniform_deficit_three he h with hs | hs | hs
  · exact (hn (isomorphic_of_support_sizes_four ha hb hx hd hs)).elim
  · exact (hn (isomorphic_of_support_sizes_three_two ha hb hx hd hs)).elim
  · exact oppositeParity_of_uniform_pair_sizes ha hb hn hx h hs

theorem trace_cube_submatrix_equiv {W : Type*} [Fintype W] [DecidableEq W]
    (M : Matrix V V ℝ) (e : W ≃ V) : trace ((M.submatrix e e)^3) = trace (M^3) := by
  rw [show (M.submatrix e e)^3 = (M.submatrix e e)*(M.submatrix e e)*(M.submatrix e e) by
    simpa only [pow_two] using pow_succ (M.submatrix e e) 2,
    show M^3 = M*M*M by simpa only [pow_two] using pow_succ M 2,
    submatrix_mul_equiv M M e e e, submatrix_mul_equiv (M*M) M e e e]
  exact Equiv.sum_comp e (fun i => (M*M*M) i i)

theorem oppositeParity_of_distinct_cube_traces (ha : A.IsAdjMatrix) (hb : B.IsAdjMatrix)
    (hn : ¬ Isomorphic A B) (hx : Feasible A B X) (he : deficit X = 3)
    (ht : trace (A^3) ≠ trace (B^3)) : OppositeParityConfiguration A B X := by
  obtain ⟨p,hp⟩ := exists_supported_assignment hx.1
  let E := align p B
  let Y := alignCols p X
  have hn' : ¬ Isomorphic A E := by
    rintro ⟨q,hq⟩
    exact hn ⟨q.trans p,hq⟩
  have he' : deficit Y = 3 := by
    unfold deficit squareSum at he ⊢
    have hsum : ∑ i, ∑ j, Y i j ^ 2 = ∑ i, ∑ j, X i j ^ 2 :=
      sum_congr rfl fun i _ => Equiv.sum_comp p (fun j => X i j ^ 2)
    rw [hsum]
    exact he
  have ht' : trace (A^3) ≠ trace (E^3) := by
    have htr : trace (E^3) = trace (B^3) := trace_cube_submatrix_equiv B p
    rwa [htr]
  obtain ⟨m,a,b,r,c,d,s,t,hs,hA,hB,hX⟩ :=
    oppositeParity_of_aligned_cube_traces ha (align_adjacency hb p) hn' (align_feasible hx p) hp he' ht'
  refine ⟨m,a,p.symm.trans b,r,c,d,s,t,hs,hA,?_,?_⟩
  · intro i j
    simpa [E,align] using hB (p.symm i) (p.symm j)
  · intro i j
    simpa [Y,alignCols] using hX i (p.symm j)

end FractionalDeficit
