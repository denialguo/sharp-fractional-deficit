import FractionalDeficit.SmallUniformClasses

open Matrix Finset

namespace FractionalDeficit

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable {A B X : Matrix V V ℝ}

private def triangleWeight (M : Matrix V V ℝ) (i j k : V) : ℝ :=
  M i j * M j k * M k i

private theorem cube_trace_expand (M : Matrix V V ℝ) :
    trace (M^3) = ∑ i, ∑ j, ∑ k, triangleWeight M i j k := by
  have cube : M^3 = M*M*M := by simpa only [pow_two] using pow_succ M 2
  simp only [cube, trace, Matrix.diag, Matrix.mul_apply, sum_mul, triangleWeight]
  exact sum_congr rfl fun i _ => sum_comm

private theorem same_pure_column (ha : A.IsAdjMatrix) (hb : B.IsAdjMatrix)
    (hx : Feasible A B X) (hd : ∀ i, 0 < X i i) (r i : V) (hr : X r r = 1) :
    A i r = B i r := by
  have h := support_class_counts ha hb hx hd r i i (.refl _)
  simpa [pure_support_class hx.1 hr] using h

private theorem same_pure_triangles (ha : A.IsAdjMatrix) (hb : B.IsAdjMatrix)
    (hx : Feasible A B X) (hd : ∀ i, 0 < X i i) (r : V) (hr : X r r = 1) :
    ∑ i, ∑ j, triangleWeight A r i j = ∑ i, ∑ j, triangleWeight B r i j := by
  classical
  let f (i : V) := A i r
  have hf (i : V) : f i = B i r := same_pure_column ha hb hx hd r i hr
  have hz (j : V) (hj : j ≠ r) : X j r = 0 :=
    off_diagonal_of_pure (fun k => X k r) (fun _ => nonneg_of_mem_doublyStochastic hx.1)
      (sum_col_of_mem_doublyStochastic hx.1 r) hr hj
  have hz' (j : V) (hj : j ≠ r) : X r j = 0 :=
    off_diagonal_of_pure (X r) (fun _ => nonneg_of_mem_doublyStochastic hx.1)
      (sum_row_of_mem_doublyStochastic hx.1 r) hr hj
  have hfix : X *ᵥ f = f := by
    ext i
    simp only [mulVec,dotProduct]
    simp_rw [hf]
    have h := congrFun (congrFun hx.2 i) r
    simp only [Matrix.mul_apply] at h
    rw [← h, ← sum_erase_add univ _ (mem_univ r)]
    have hzero : ∑ k ∈ univ.erase r, A i k * X k r = 0 :=
      sum_eq_zero fun k hk => by simp [hz k (ne_of_mem_erase hk)]
    rw [hzero,zero_add,hr,mul_one]
    exact hf i
  have hfix' : Xᵀ *ᵥ f = f := by
    ext i
    simp only [mulVec,dotProduct,transpose_apply]
    have h := congrFun (congrFun hx.2 r) i
    simp only [Matrix.mul_apply] at h
    simp_rw [f,ha.symm.apply r _,mul_comm (X _ i)]
    rw [h, ← sum_erase_add univ _ (mem_univ r)]
    have hzero : ∑ k ∈ univ.erase r, X r k * B k i = 0 :=
      sum_eq_zero fun k hk => by simp [hz' k (ne_of_mem_erase hk)]
    rw [hzero,zero_add,hr,one_mul,hb.symm.apply i r,← hf i]
    exact ha.symm.apply r i
  have hdot (u v : V → ℝ) :
      dotProduct u (X *ᵥ v) = dotProduct (Xᵀ *ᵥ u) v := by
    simp only [dotProduct,mulVec,transpose_apply,mul_sum,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have heq : dotProduct f (A *ᵥ f) = dotProduct f (B *ᵥ f) := calc
    _ = dotProduct f (A *ᵥ (X *ᵥ f)) := by rw [hfix]
    _ = dotProduct f (X *ᵥ (B *ᵥ f)) := by rw [mulVec_mulVec,hx.2,← mulVec_mulVec]
    _ = _ := by rw [hdot,hfix']
  have heval (M : Matrix V V ℝ) (hM : M.IsAdjMatrix) (hm : ∀ i, f i = M i r) :
      dotProduct f (M *ᵥ f) = ∑ i, ∑ j, triangleWeight M r i j := by
    simp only [dotProduct,mulVec,mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [hm i,hm j,triangleWeight,hM.symm.apply r i,mul_assoc]
  rwa [heval A ha (fun _ => rfl),heval B hb hf] at heq

/-- Stripping pure vertices preserves the difference of the cube traces
of the two adjacency matrices. -/
theorem mixedRestriction_cube_trace_sub (ha : A.IsAdjMatrix) (hb : B.IsAdjMatrix)
    (hx : Feasible A B X) (hd : ∀ i, 0 < X i i) :
    trace ((mixedRestriction X A)^3) - trace ((mixedRestriction X B)^3) =
      trace (A^3) - trace (B^3) := by
  classical
  let d (i j k : V) := triangleWeight A i j k - triangleWeight B i j k
  let z (i j k : V) := if X i i = 1 then d i j k else 0
  let g (i j k : V) := if X i i ≠ 1 ∧ X j j ≠ 1 ∧ X k k ≠ 1 then d i j k else 0
  have hc (i j k : V) : d i j k = d j k i := by dsimp [d,triangleWeight]; ring
  have hAt (i j : V) (h : X i i = 1) : A i j = B i j := by
    rw [ha.symm.apply j i,hb.symm.apply j i]
    exact same_pure_column ha hb hx hd i j h
  have hAt' (i j : V) (h : X j j = 1) : A i j = B i j :=
    same_pure_column ha hb hx hd j i h
  have hsplit (i j k : V) : d i j k = g i j k + z i j k + z j k i + z k i j := by
    have hc' : d k i j = d i j k := hc k i j
    simp only [g,z,← hc i j k,hc']
    by_cases hi : X i i = 1 <;> by_cases hj : X j j = 1 <;> by_cases hk : X k k = 1 <;>
      simp [hi,hj,hk,d,triangleWeight,hAt,hAt']
  have hz (i : V) : ∑ j, ∑ k, z i j k = 0 := by
    by_cases hi : X i i = 1
    · simp only [z,hi,if_true,d,sum_sub_distrib]
      exact sub_eq_zero.mpr (same_pure_triangles ha hb hx hd i hi)
    · simp [z,hi]
  have h₁ : ∑ i, ∑ j, ∑ k, z i j k = 0 := sum_eq_zero fun i _ => hz i
  have h₂ : ∑ i, ∑ j, ∑ k, z j k i = 0 := by
    rw [sum_comm]
    exact sum_eq_zero fun j _ => (sum_comm (f := fun i k => z j k i)).trans (hz j)
  have h₃ : ∑ i, ∑ j, ∑ k, z k i j = 0 := by
    calc
      _ = ∑ i, ∑ k, ∑ j, z k i j := sum_congr rfl fun _ _ => sum_comm
      _ = ∑ k, ∑ i, ∑ j, z k i j := sum_comm
      _ = 0 := h₁
  have hmix : (∑ i : MixedVertices X, ∑ j : MixedVertices X, ∑ k : MixedVertices X,
      d i.val j.val k.val) = ∑ i, ∑ j, ∑ k, g i j k := by
    have hu (f : V → ℝ) :
        (∑ i : MixedVertices X, f i.val) = ∑ i, if X i i ≠ 1 then f i else 0 := by
      rw [← subtype_univ (fun i => X i i ≠ 1), sum_subtype_eq_sum_filter, sum_filter]
    rw [hu (fun i => ∑ j : MixedVertices X, ∑ k : MixedVertices X, d i j.val k.val)]
    apply sum_congr rfl
    intro i _
    by_cases hi : X i i = 1
    · simp [g,hi]
    · rw [if_pos hi, hu (fun j => ∑ k : MixedVertices X, d i j k.val)]
      apply sum_congr rfl
      intro j _
      by_cases hj : X j j = 1
      · simp [g,hj]
      · rw [if_pos hj,hu (d i j)]
        simp [g,hi,hj]
  simp only [cube_trace_expand,← sum_sub_distrib]
  change (∑ i : MixedVertices X, ∑ j : MixedVertices X, ∑ k : MixedVertices X,
    d i.val j.val k.val) = ∑ i, ∑ j, ∑ k, d i j k
  rw [hmix]
  conv_rhs => simp only [hsplit,sum_add_distrib,h₁,h₂,h₃,add_zero]

/-- Neighbor weight into the class of `c` for a prescribed equivalence relation. -/
noncomputable def classNeighborWeight (s : Setoid V) (M : Matrix V V ℝ) (c i : V) : ℝ := by
  classical
  exact ∑ j ∈ univ.filter (s.r c), M i j

/-- The finite combinatorial assertion needed to finish the equality classification. -/
def SmallCoreTriangleRigidity (V : Type*) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (s : Setoid V) (A B : Matrix V V ℝ), Fintype.card V ≤ 6 →
    (∀ i, ∃ j, i ≠ j ∧ s.r i j) → A.IsAdjMatrix → B.IsAdjMatrix →
    (∀ c i j, s.r i j → classNeighborWeight s A c i = classNeighborWeight s B c j) →
    trace (A^3) = trace (B^3) → ∃ p : Equiv.Perm V, (∀ i, s.r i (p i)) ∧ Relabels A B p

private theorem support_of_mixed_has_pair (hx : X ∈ doublyStochastic ℝ V) (i : MixedVertices X) :
    ∃ j : MixedVertices X, i ≠ j ∧ SupportRelated X i.val j.val := by
  classical
  have hp : ∃ j : V, j ≠ i.val ∧ 0 < X i j := by
    by_contra! hn
    have hz : ∑ j ∈ univ.erase i.val, X i j = 0 :=
      sum_eq_zero fun j hj => le_antisymm (hn j (ne_of_mem_erase hj)) (nonneg_of_mem_doublyStochastic hx)
    have hr := sum_row_of_mem_doublyStochastic hx i.val
    rw [← sum_erase_add univ _ (mem_univ i.val), hz, zero_add] at hr
    exact i.property hr
  obtain ⟨j,hij,hpos⟩ := hp
  have hj : X j j ≠ 1 := by
    intro he
    have hz := off_diagonal_of_pure (fun k => X k j) (fun k => nonneg_of_mem_doublyStochastic hx)
      (sum_col_of_mem_doublyStochastic hx j) he hij.symm
    linarith
  exact ⟨⟨j,hj⟩,fun he => hij (congrArg Subtype.val he).symm,.rel _ _ hpos⟩

private def mixedSetoid (X : Matrix V V ℝ) : Setoid (MixedVertices X) where
  r i j := SupportRelated X i.val j.val
  iseqv := ⟨fun _ => .refl _,fun h => .symm _ _ h,fun h k => .trans _ _ _ h k⟩

private theorem mixedClass_weight (hx : X ∈ doublyStochastic ℝ V)
    (M : Matrix V V ℝ) (c i : MixedVertices X) :
    classNeighborWeight (mixedSetoid X) (mixedRestriction X M) c i =
      ∑ j ∈ supportClass X c.val, M i.val j := by
  classical
  unfold classNeighborWeight
  have hsub (j : V) (hj : SupportRelated X c.val j) : X j j ≠ 1 := by
    intro hp
    have hmem := (mem_supportClass j c.val).mpr (Relation.EqvGen.symm _ _ hj)
    rw [pure_support_class hx hp,mem_singleton] at hmem
    exact c.property (hmem.symm ▸ hp)
  let F (j : V) : ℝ := if SupportRelated X c.val j then M i.val j else 0
  simp only [sum_filter,mixedSetoid,mixedRestriction]
  change (∑ j : MixedVertices X, F j.val) = ∑ j ∈ supportClass X c.val, M i.val j
  rw [← subtype_univ (fun j => X j j ≠ 1), sum_subtype_eq_sum_filter,
    sum_subset (filter_subset _ _) (fun j _ hn => if_neg (fun hj => hn (mem_filter.mpr ⟨mem_univ j,hsub j hj⟩)))]
  simp [F,supportClass,sum_filter]

/-- Proving the small equitable-core assertion suffices for the complete
universal equality classification. -/
theorem equality_classification_of_small_cores
    (hcore : ∀ (W : Type u) [Fintype W] [DecidableEq W], SmallCoreTriangleRigidity W)
    (ha : A.IsAdjMatrix) (hb : B.IsAdjMatrix) (hn : ¬ Isomorphic A B) (hx : Feasible A B X) :
    deficit X = 3 ↔ OppositeParityConfiguration A B X := by
  classical
  refine ⟨fun he => ?_,oppositeParity_deficit⟩
  apply oppositeParity_of_distinct_cube_traces ha hb hn hx he
  intro ht
  obtain ⟨p,hp,hsize⟩ := extremizer_mixed_core ha hb hn hx he
  let Y := alignCols p X
  let E := align p B
  have hY : Feasible A E Y := align_feasible hx p
  have hE : E.IsAdjMatrix := align_adjacency hb p
  have hsize' : Fintype.card (MixedVertices Y) ≤ 6 := by
    rw [Fintype.card_subtype]
    exact hsize
  have ht' : trace (A^3) = trace (E^3) := by
    have htr : trace (E^3) = trace (B^3) := trace_cube_submatrix_equiv B p
    rwa [htr]
  have hcoretrace : trace ((mixedRestriction Y A)^3) = trace ((mixedRestriction Y E)^3) := by
    have hd := mixedRestriction_cube_trace_sub ha hE hY hp
    rwa [ht',sub_self,sub_eq_zero] at hd
  let s := mixedSetoid Y
  have heq (c i j : MixedVertices Y) (h : s.r i j) :
      classNeighborWeight s (mixedRestriction Y A) c i =
        classNeighborWeight s (mixedRestriction Y E) c j := by
    dsimp only [s]
    rw [mixedClass_weight hY.1,mixedClass_weight hY.1]
    exact support_class_counts ha hE hY hp c.val i.val j.val h
  have hc : SmallCoreTriangleRigidity (MixedVertices Y) := hcore (MixedVertices Y)
  obtain ⟨q,hq,hr⟩ := hc s (mixedRestriction Y A) (mixedRestriction Y E)
    hsize' (support_of_mixed_has_pair hY.1) (mixedRestriction_adjacency Y ha)
    (mixedRestriction_adjacency Y hE) heq hcoretrace
  obtain ⟨r,hr⟩ := support_class_extension ha hE hY hp q hq hr
  exact hn ⟨r.trans p,hr⟩

end FractionalDeficit
