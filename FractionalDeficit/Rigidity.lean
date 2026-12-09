import FractionalDeficit.AssignmentDual
import FractionalDeficit.Sharp

open Matrix Finset
open scoped BigOperators

namespace FractionalDeficit

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A B X : Matrix V V ℝ}

theorem extremizer_supported_assignment (ha : IsAdjMatrix A) (hb : IsAdjMatrix B)
    (hn : ¬ Isomorphic A B) (hx : Feasible A B X) (hD : deficit X = 3)
    (p : Equiv.Perm V) (hp : ∀ i, 0 < X i (p i)) :
    assignmentWeight X p = squareSum X := by
  apply supported_assignment_at_saturation X hx.1 p hp
  intro q
  have h := assignment_weight_bound ha hb hn hx q
  unfold deficit at hD
  linarith

/-- Every extremizer has a supported alignment with at most six mixed rows. -/
theorem extremizer_mixed_core (ha : IsAdjMatrix A) (hb : IsAdjMatrix B)
    (hn : ¬ Isomorphic A B) (hx : Feasible A B X) (hD : deficit X = 3) :
    ∃ p : Equiv.Perm V, (∀ i, 0 < X i (p i)) ∧
      (univ.filter fun i => X i (p i) ≠ 1).card ≤ 6 := by
  classical
  obtain ⟨p,hp⟩ := exists_supported_assignment hx.1
  let Y := alignCols p X
  have hY : Y ∈ doublyStochastic ℝ V :=
    (align_feasible (A := 0) (B := 0) (X := X) ⟨hx.1,by simp⟩ p).1
  have he : squareSum Y = squareSum X := by
    exact sum_congr rfl fun i _ => Equiv.sum_comp p (fun j => X i j ^ 2)
  have hs : (∑ i, Y i i) = squareSum Y := by
    rw [he]
    exact extremizer_supported_assignment ha hb hn hx hD p hp
  have hm (q : Equiv.Perm V) : assignmentWeight Y q ≤ ∑ i, Y i i := by
    rw [hs, he]
    have hbnd := assignment_weight_bound ha hb hn hx (q.trans p)
    unfold deficit at hD
    change assignmentWeight X (q.trans p) ≤ _
    linarith
  refine ⟨p,hp,?_⟩
  have h := mixed_rows_bound_of_diagonal_saturation Y hY hp hm hs
  have hf : deficit Y = 3 := by
    unfold deficit
    rw [he]
    exact hD
  rw [hf] at h
  norm_num at h
  exact_mod_cast h

/-- Integral rows need no additional edge checks when rounding inside the
positive support. The only required adjacency comparisons are on mixed rows. -/
theorem supported_mixed_extension (ha : IsAdjMatrix A) (hb : IsAdjMatrix B)
    (hx : Feasible A B X) (p : Equiv.Perm V) (hp : ∀ i, 0 < X i (p i))
    (hm : ∀ i j, X i (p i) ≠ 1 → X j (p j) ≠ 1 → A i j = B (p i) (p j)) :
    Relabels A B p := by
  intro i j
  by_contra hc
  have hcov := disagreement_cover (A := A) (B := align p B) (X := alignCols p X)
    ha (align_adjacency hb p) (align_feasible hx p) (show A i j ≠ align p B i j from hc)
  change 1 ≤ (1-X i (p i)) + (1-X j (p j)) at hcov
  exact hc (hm i j (by intro h; linarith [hp j]) (by intro h; linarith [hp i]))

abbrev MixedVertices (X : Matrix V V ℝ) := {i : V // X i i ≠ 1}

def mixedRestriction (X M : Matrix V V ℝ) : Matrix (MixedVertices X) (MixedVertices X) ℝ :=
  fun i j => M i.val j.val

omit [Fintype V] [DecidableEq V] in
theorem mixedRestriction_adjacency (X : Matrix V V ℝ) (ha : IsAdjMatrix A) :
    IsAdjMatrix (mixedRestriction X A) :=
  ⟨fun i j => ha.zero_or_one i j, Matrix.ext fun i j => ha.symm.apply i j,
    fun i => ha.apply_diag i⟩

theorem off_diagonal_of_pure (f : V → ℝ) (hn : ∀ i, 0 ≤ f i) (hs : ∑ i, f i = 1)
    {i j : V} (hi : f i = 1) (hj : j ≠ i) : f j = 0 := by
  classical
  have hh := sum_erase_add univ f (mem_univ i)
  have hg : f j ≤ ∑ k ∈ univ.erase i, f k :=
    single_le_sum (fun k _ => hn k) (mem_erase.mpr ⟨hj,mem_univ _⟩)
  linarith [hn j]

omit [DecidableEq V] in
private theorem mixed_sum (X : Matrix V V ℝ) (f : V → ℝ)
    (h : ∀ i, X i i = 1 → f i = 0) :
    (∑ i : MixedVertices X, f i.val) = ∑ i, f i := by
  classical
  rw [← subtype_univ (fun i => X i i ≠ 1), sum_subtype_eq_sum_filter]
  exact sum_subset (filter_subset _ _) (fun i _ hi => h i (by simpa using hi))

/-- Restriction to the mixed rows and columns of an aligned fractional
isomorphism is still a fractional isomorphism. -/
theorem mixedRestriction_feasible (h : Feasible A B X) :
    Feasible (mixedRestriction X A) (mixedRestriction X B) (mixedRestriction X X) := by
  classical
  have hrow (i : V) := sum_row_of_mem_doublyStochastic h.1 i
  have hcol (j : V) := sum_col_of_mem_doublyStochastic h.1 j
  have hn (i j : V) : 0 ≤ X i j := nonneg_of_mem_doublyStochastic h.1
  have hz₁ (i : MixedVertices X) (j : V) (hj : X j j = 1) : X i.val j = 0 :=
    off_diagonal_of_pure (fun k => X k j) (fun k => hn k j) (hcol j) hj
      (fun he => i.property (by rw [he, hj]))
  have hz₂ (j : MixedVertices X) (i : V) (hi : X i i = 1) : X i j.val = 0 :=
    off_diagonal_of_pure (X i) (hn i) (hrow i) hi
      (fun he => j.property (by rw [he, hi]))
  refine ⟨?_,?_⟩
  · rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j => hn i j, ?_, ?_⟩
    · intro i
      exact (mixed_sum X (X i) (hz₁ i)).trans (hrow i)
    · intro j
      exact (mixed_sum X (fun i => X i j) (hz₂ j)).trans (hcol j)
  · ext i j
    simp only [Matrix.mul_apply, mixedRestriction]
    rw [mixed_sum X (fun k => A i k * X k j) (fun k hk => by simp [hz₂ j k hk]),
      mixed_sum X (fun k => X i k * B k j) (fun k hk => by simp [hz₁ i k hk])]
    exact congrFun (congrFun h.2 i.val) j.val

/-- Deleting integral rows together with their aligned columns preserves
the Frobenius deficit. -/
theorem mixedRestriction_deficit (hx : X ∈ doublyStochastic ℝ V) :
    deficit (mixedRestriction X X) = deficit X := by
  classical
  have hrow (i : V) := sum_row_of_mem_doublyStochastic hx i
  have hcol (j : V) := sum_col_of_mem_doublyStochastic hx j
  have hn (i j : V) : 0 ≤ X i j := nonneg_of_mem_doublyStochastic hx
  have hi (i : MixedVertices X) :
      ∑ j : MixedVertices X, (X i.val j.val)^2 = ∑ j, X i.val j ^ 2 := by
    refine mixed_sum X (fun j => X i.val j ^ 2) ?_
    intro j hj
    change X i.val j ^ 2 = 0
    rw [off_diagonal_of_pure (fun k => X k j) (fun k => hn k j) (hcol j) (j := i.val) hj
      (fun he => i.property (by rw [he, hj])), zero_pow (by decide)]
  have ho (i : V) (hp : X i i = 1) : 1 - ∑ j, X i j ^ 2 = 0 := by
    rw [← sum_erase_add univ (fun j => X i j ^ 2) (mem_univ i)]
    have hz : ∑ j ∈ univ.erase i, X i j ^ 2 = 0 := by
      apply sum_eq_zero
      intro j hj
      rw [off_diagonal_of_pure (X i) (hn i) (hrow i) hp (ne_of_mem_erase hj), zero_pow (by decide)]
    simp [hz,hp]
  unfold deficit squareSum
  simp only [mixedRestriction]
  simp_rw [hi]
  have hs := mixed_sum X (fun i => 1 - ∑ j, X i j ^ 2) ho
  simpa [sum_sub_distrib] using hs

end FractionalDeficit
