import FractionalDeficit.Disagreement

open Matrix Finset
open scoped BigOperators

namespace FractionalDeficit

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A B X : Matrix V V ℝ}

theorem exists_supported_assignment (hx : X ∈ doublyStochastic ℝ V) :
    ∃ p : Equiv.Perm V, ∀ i, 0 < X i (p i) := by
  classical
  obtain ⟨w, hnon, hsum, he⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hx
  have hpos : ∃ p, 0 < w p := by
    by_contra! h
    have : (∑ p, w p) ≤ 0 := sum_nonpos fun p _ => h p
    linarith
  obtain ⟨p, hp⟩ := hpos
  refine ⟨p, fun i => ?_⟩
  have he' : ∑ q, w q * q.permMatrix ℝ i (p i) = X i (p i) := by
    simpa [Matrix.sum_apply, Matrix.smul_apply] using congrFun (congrFun he i) (p i)
  rw [← he']
  apply lt_of_lt_of_le hp
  calc
    w p = w p * p.permMatrix ℝ i (p i) := by
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
    _ ≤ ∑ q, w q * q.permMatrix ℝ i (p i) := by
      apply single_le_sum (f := fun q : Equiv.Perm V => w q * q.permMatrix ℝ i (p i)) _ (mem_univ p)
      intro q _
      apply mul_nonneg (hnon q)
      simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
      split <;> norm_num

private theorem repair_assignment (a : V → ℝ) (g : Equiv.Perm V) :
    ∃ q : Equiv.Perm V, (∀ i, a (q i) = a i) ∧
      ∀ i, a (g i) = a i → q i = g i := by
  classical
  let f (c : ℝ) : {i : {i : V // a i = c} // a (g i.val) = c} → {i : V // a i = c} :=
    fun i => ⟨g i.val.val, i.property⟩
  have hf (c : ℝ) : Function.Injective (f c) := by
    intro i j h
    exact Subtype.ext (Subtype.ext (g.injective (congrArg Subtype.val h)))
  let go (c : ℝ) : {i : V // a i = c} ≃ {i : V // a i = c} :=
    (Equiv.ofInjective (f c) (hf c)).extendSubtype
  refine ⟨Equiv.ofFiberEquiv go, Equiv.ofFiberEquiv_map go, ?_⟩
  intro i hi
  let x : {j : V // a j = a i} := ⟨i, rfl⟩
  have hx : a (g x.val) = a i := hi
  exact congrArg Subtype.val (Equiv.extendSubtype_apply_of_mem (Equiv.ofInjective (f (a i)) (hf (a i))) x hx)

theorem exists_optimal_degree_assignment (ha : IsAdjMatrix A) (hb : IsAdjMatrix B)
    (hx : Feasible A B X) :
    ∃ p : Equiv.Perm V, (∀ i, degree A i = degree B (p i)) ∧
      ∀ q, assignmentWeight X q ≤ assignmentWeight X p := by
  classical
  obtain ⟨q, _, hq⟩ := exists_max_image univ (assignmentWeight X) ⟨Equiv.refl V, mem_univ _⟩
  obtain ⟨p0, hp0⟩ := exists_supported_assignment hx.1
  have hd (i : V) := degree_transport ha hb hx i (p0 i) (hp0 i)
  obtain ⟨r, hr, hr'⟩ := repair_assignment (degree A) (q.trans p0.symm)
  let p := r.trans p0
  have hp (i : V) : degree A i = degree B (p i) := (hr i).symm.trans (hd (r i))
  refine ⟨p, hp, fun s => (hq s (mem_univ s)).trans ?_⟩
  apply sum_le_sum
  intro i _
  by_cases hz : X i (q i) = 0
  · rw [hz]
    exact nonneg_of_mem_doublyStochastic hx.1
  · have hpos := lt_of_le_of_ne (nonneg_of_mem_doublyStochastic hx.1 (i := i) (j := q i)) (Ne.symm hz)
    have he : degree A ((q.trans p0.symm) i) = degree A i := by
      have he := hd (p0.symm (q i))
      rw [p0.apply_symm_apply] at he
      exact he.trans (degree_transport ha hb hx i (q i) hpos).symm
    have hh : p i = q i := by simp [p, hr' i he]
    rw [hh]

/-- Relabel the target along the chosen assignment. -/
def align (p : Equiv.Perm V) (B : Matrix V V ℝ) : Matrix V V ℝ :=
  fun i j => B (p i) (p j)

def alignCols (p : Equiv.Perm V) (X : Matrix V V ℝ) : Matrix V V ℝ :=
  fun i j => X i (p j)

omit [Fintype V] [DecidableEq V] in
theorem align_adjacency (hb : IsAdjMatrix B) (p : Equiv.Perm V) :
    IsAdjMatrix (align p B) := by
  constructor
  · exact fun i j => hb.zero_or_one (p i) (p j)
  · ext i j
    exact hb.symm.apply (p i) (p j)
  · exact fun i => hb.apply_diag (p i)

theorem align_feasible (hx : Feasible A B X) (p : Equiv.Perm V) :
    Feasible A (align p B) (alignCols p X) := by
  constructor
  · rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j => nonneg_of_mem_doublyStochastic hx.1, ?_, ?_⟩
    · intro i
      exact (Equiv.sum_comp p (X i)).trans (sum_row_of_mem_doublyStochastic hx.1 i)
    · intro j
      exact sum_col_of_mem_doublyStochastic hx.1 (p j)
  · ext i j
    simp only [Matrix.mul_apply, align, alignCols]
    rw [Equiv.sum_comp p (fun k => X i k * B k (p j))]
    exact congrFun (congrFun hx.2 i) (p j)

omit [DecidableEq V] in
theorem align_degree (p : Equiv.Perm V) (i : V) : degree (align p B) i = degree B (p i) :=
  Equiv.sum_comp p (B (p i))

theorem align_transposition (p : Equiv.Perm V)
    (hp : ∀ q, assignmentWeight X q ≤ assignmentWeight X p)
    (i j : V) (hij : i ≠ j) :
    alignCols p X i j + alignCols p X j i ≤ alignCols p X i i + alignCols p X j j := by
  classical
  have h := hp ((Equiv.swap i j).trans p)
  let S : Finset V := {i,j}
  have hs (k : V) (hk : k ∈ univ \ S) : Equiv.swap i j k = k := by
    have hn := (mem_sdiff.mp hk).2
    simp [S] at hn
    exact Equiv.swap_apply_of_ne_of_ne hn.1 hn.2
  unfold assignmentWeight at h
  rw [← sum_sdiff (subset_univ S), ← sum_sdiff (subset_univ S)] at h
  have he : (∑ k ∈ univ \ S, X k (((Equiv.swap i j).trans p) k)) =
      ∑ k ∈ univ \ S, X k (p k) :=
    sum_congr rfl fun k hk => by simp [hs k hk]
  rw [he, add_le_add_iff_left] at h
  simpa [S, hij, alignCols, sum_insert, add_comm] using h

end FractionalDeficit
