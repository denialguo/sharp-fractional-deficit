import FractionalDeficit.Rigidity

open Matrix Finset
open scoped BigOperators

namespace FractionalDeficit

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A B X : Matrix V V ℝ}

/-- The connected classes of the positive entries after a supported alignment. -/
def SupportRelated (X : Matrix V V ℝ) : V → V → Prop :=
  Relation.EqvGen (fun i j => 0 < X i j)

/-- The vertices belonging to the support class represented by `c`. -/
noncomputable def supportClass (X : Matrix V V ℝ) (c : V) : Finset V := by
  classical
  exact univ.filter (SupportRelated X c)

omit [DecidableEq V] in
@[simp]
theorem mem_supportClass (i j : V) : j ∈ supportClass X i ↔ SupportRelated X i j := by
  simp [supportClass]

omit [DecidableEq V] in
theorem supportClass_eq_iff (i j : V) :
    supportClass X i = supportClass X j ↔ SupportRelated X i j := by
  constructor
  · intro h
    have hj : j ∈ supportClass X j := (mem_supportClass j j).mpr (.refl _)
    exact (mem_supportClass i j).mp (h.symm ▸ hj)
  · intro h
    ext k
    simp only [mem_supportClass]
    exact ⟨fun hk => .trans _ _ _ (.symm _ _ h) hk, fun hk => .trans _ _ _ h hk⟩

/-- The partition into distinct support classes, as a finite set of finite sets. -/
noncomputable def supportClasses (X : Matrix V V ℝ) : Finset (Finset V) :=
  univ.image (supportClass X)

theorem supportClass_fiber (c : Finset V) (hc : c ∈ supportClasses X) :
    univ.filter (fun i => supportClass X i = c) = c := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp hc
  ext i
  simp only [mem_filter, mem_univ, true_and, supportClass_eq_iff, mem_supportClass]
  exact ⟨fun h => .symm _ _ h, fun h => .symm _ _ h⟩

theorem supportClass_nonempty (c : Finset V) (hc : c ∈ supportClasses X) : c.Nonempty := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp hc
  exact ⟨j,(mem_supportClass j j).mpr (.refl _)⟩

theorem averaging_transport (hx : X ∈ doublyStochastic ℝ V)
    (a b : V → ℝ) (h1 : X *ᵥ b = a) (h2 : Xᵀ *ᵥ a = b)
    {i j : V} (hij : 0 < X i j) : a i = b j := by
  have hp (k l : V) : 0 ≤ X k l := nonneg_of_mem_doublyStochastic hx
  have hs (a b : V → ℝ) :
      (∑ k, ∑ l, X k l * (a k - b l)^2) =
        (∑ k, (a k)^2) + (∑ l, (b l)^2) - 2 * ∑ k, a k * (X *ᵥ b) k := by
    have hu (k l : V) :
        X k l * (a k - b l)^2 = a k^2 * X k l + b l^2 * X k l - 2 * (a k * (X k l * b l)) := by ring
    simp_rw [hu, sum_sub_distrib, sum_add_distrib, ← mul_sum]
    simp_rw [sum_row_of_mem_doublyStochastic hx, mul_one]
    rw [show (∑ k, ∑ l, b l ^ 2 * X k l) = ∑ l, (b l)^2 by
      rw [sum_comm]
      simp_rw [← mul_sum, sum_col_of_mem_doublyStochastic hx, mul_one]]
    rfl
  have hab : (∑ k, a k * (X *ᵥ b) k) =
      ∑ l, b l * (Xᵀ *ᵥ a) l := by
    simp only [mulVec, dotProduct, transpose_apply, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hz : ∑ k, ∑ l, X k l * (a k - b l)^2 = 0 := by
    rw [hs, h1]
    rw [h1, h2] at hab
    simp only [pow_two]
    linarith
  have hnon (k l : V) : 0 ≤ X k l * (a k - b l)^2 :=
    mul_nonneg (hp k l) (sq_nonneg _)
  have hi : (∑ l, X i l * (a i - b l)^2) = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun k _ => sum_nonneg (fun l _ => hnon k l))).mp hz i (mem_univ i)
  have hj := (sum_eq_zero_iff_of_nonneg (fun l _ => hnon i l)).mp hi j (mem_univ j)
  rcases mul_eq_zero.mp hj with h | h
  · linarith
  · exact sub_eq_zero.mp (pow_eq_zero h)

/-- The two graphs have equal neighbor counts into each support class. These
counts are constant on a support class. -/
theorem support_class_counts (ha : A.IsAdjMatrix) (hb : B.IsAdjMatrix)
    (hx : Feasible A B X) (hd : ∀ i, 0 < X i i) (c i j : V)
    (hij : SupportRelated X i j) :
    ∑ k ∈ supportClass X c, A i k = ∑ k ∈ supportClass X c, B j k := by
  classical
  let f (k : V) : ℝ := if SupportRelated X c k then 1 else 0
  have rel (i j : V) (h : 0 < X i j) :
      SupportRelated X c i ↔ SupportRelated X c j :=
    ⟨fun h' => Relation.EqvGen.trans _ _ _ h' (.rel _ _ h),
     fun h' => Relation.EqvGen.trans _ _ _ h' (.symm _ _ (.rel _ _ h))⟩
  have hfix : X *ᵥ f = f := by
    ext i
    rw [mulVec, dotProduct]
    have hh : (∑ j, X i j * f j) = ∑ j, X i j * f i := by
      apply sum_congr rfl
      intro j _
      by_cases hz : X i j = 0
      · simp [hz]
      · have hp := lt_of_le_of_ne (nonneg_of_mem_doublyStochastic hx.1 (i := i) (j := j)) (Ne.symm hz)
        simp only [f, rel i j hp]
    rw [hh,← sum_mul,sum_row_of_mem_doublyStochastic hx.1,one_mul]
  have hfix' : Xᵀ *ᵥ f = f := by
    ext j
    rw [mulVec,dotProduct]
    change (∑ i, X i j * f i) = f j
    have hm : (∑ i, X i j * f i) = ∑ i, X i j * f j := by
      apply sum_congr rfl
      intro i _
      by_cases hz : X i j = 0
      · simp [hz]
      · have hp := lt_of_le_of_ne (nonneg_of_mem_doublyStochastic hx.1 (i := i) (j := j)) (Ne.symm hz)
        simp only [f, rel i j hp]
    rw [hm,← sum_mul,sum_col_of_mem_doublyStochastic hx.1,one_mul]
  let a := A *ᵥ f
  let b := B *ᵥ f
  have ha' : X *ᵥ b = a := by
    dsimp only [a,b]
    rw [mulVec_mulVec,← hx.2,← mulVec_mulVec,hfix]
  have hb' : Xᵀ *ᵥ a = b := by
    have he := congrArg Matrix.transpose hx.2
    rw [transpose_mul,transpose_mul,ha.symm,hb.symm] at he
    dsimp only [a,b]
    rw [mulVec_mulVec,he,← mulVec_mulVec,hfix']
  have eqdiag (i : V) : a i = b i := averaging_transport hx.1 a b ha' hb' (hd i)
  have constA : a i = a j := by
    induction hij with
    | rel i j hj => exact (averaging_transport hx.1 a b ha' hb' hj).trans (eqdiag j).symm
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have he := constA.trans (eqdiag j)
  simpa [supportClass,a,b,mulVec,dotProduct,f,mul_ite,sum_filter] using he

theorem pure_support_class (hx : X ∈ doublyStochastic ℝ V) {r : V} (hr : X r r = 1) :
    supportClass X r = {r} := by
  classical
  have step {i j : V} (h : SupportRelated X i j) : i = r ↔ j = r := by
    induction h with
    | rel i j h =>
      constructor
      · intro he
        subst i
        by_contra hne
        rw [off_diagonal_of_pure (X r) (fun k => nonneg_of_mem_doublyStochastic hx)
          (sum_row_of_mem_doublyStochastic hx r) hr hne] at h
        exact (lt_irrefl 0) h
      · intro he
        subst j
        by_contra hne
        rw [off_diagonal_of_pure (fun k => X k r) (fun k => nonneg_of_mem_doublyStochastic hx)
          (sum_col_of_mem_doublyStochastic hx r) hr hne] at h
        exact (lt_irrefl 0) h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  ext j
  simp only [supportClass, mem_filter, mem_univ, true_and, mem_singleton]
  exact ⟨fun h => (step h).mp rfl, fun h => h ▸ Relation.EqvGen.refl _⟩

private theorem same_at_pure (ha : A.IsAdjMatrix) (hb : B.IsAdjMatrix)
    (hx : Feasible A B X) (hd : ∀ i, 0 < X i i) {r i j : V} (hr : X r r = 1)
    (hij : SupportRelated X i j) : A i r = B j r := by
  have h := support_class_counts ha hb hx hd r i j hij
  simpa [pure_support_class hx.1 hr] using h

/-- A class-preserving isomorphism on the mixed vertices extends by fixing all
pure vertices. The permutation need only respect the classes of the support. -/
theorem support_class_extension (ha : A.IsAdjMatrix) (hb : B.IsAdjMatrix)
    (hx : Feasible A B X) (hd : ∀ i, 0 < X i i) (p : Equiv.Perm (MixedVertices X))
    (hp : ∀ i, SupportRelated X i.val (p i).val)
    (he : Relabels (mixedRestriction X A) (mixedRestriction X B) p) :
    Isomorphic A B := by
  classical
  let e := p.extendDomain (Equiv.refl (MixedVertices X))
  have hm (i : V) (h : X i i ≠ 1) : e i = (p ⟨i, h⟩).val :=
    p.extendDomain_apply_subtype (Equiv.refl (MixedVertices X)) h
  have hf (i : V) (h : X i i = 1) : e i = i :=
    p.extendDomain_apply_not_subtype (Equiv.refl (MixedVertices X)) (not_not_intro h)
  have hrelated (i : V) : SupportRelated X i (e i) := by
    by_cases hi : X i i = 1
    · rw [hf i hi]
      exact Relation.EqvGen.refl _
    · rw [hm i hi]
      exact hp ⟨i,hi⟩
  refine ⟨e, fun i j => ?_⟩
  by_cases hj : X j j = 1
  · rw [hf j hj]
    exact same_at_pure ha hb hx hd hj (hrelated i)
  by_cases hi : X i i = 1
  · rw [hf i hi, ha.symm.apply j i, hb.symm.apply (e j) i]
    exact same_at_pure ha hb hx hd hi (hrelated j)
  rw [hm i hi, hm j hj]
  exact he ⟨i, hi⟩ ⟨j, hj⟩

end FractionalDeficit
