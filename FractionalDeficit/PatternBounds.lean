import FractionalDeficit.Coverage

open Matrix Finset

namespace FractionalDeficit.Local

theorem bound_of_lookup {V : Type*} [Fintype V] [DecidableEq V] {k w : ℕ}
    {A B X : Matrix V V ℝ} (ha : IsAdjMatrix A) (hb : IsAdjMatrix B) (hx : Feasible A B X)
    (hopt : ∀ i j, i ≠ j → X i j + X j i ≤ X i i + X j j)
    (f : Fin k ↪ V) (a b : BitVec w)
    (heA : ∀ i j, (decode k a.toNat i j : ℝ) = A (f i) (f j))
    (heB : ∀ i j, (decode k b.toNat i j : ℝ) = B (f i) (f j))
    (entries : List Entry)
    (hc : entries.all (checkEntry k) = true)
    (hm : entries.any (matchEntry a b) = true) : 3 ≤ offMass X univ := by
  obtain ⟨e, he, hab⟩ := List.any_eq_true.mp hm
  have ⟨ha',hb'⟩ : a.toNat = e.1 ∧ b.toNat = e.2.1 := by
    simpa only [matchEntry, Bool.and_eq_true, beq_iff_eq] using hab
  have hg := List.all_eq_true.mp hc e he
  have ht := certificate_sound _ _ _ hg (point X f) (point_nonneg hx.1 f)
    (restriction_constraints ha hb hx hopt f _ _ (ha' ▸ heA) (hb' ▸ heB))
  exact (restriction_objective f) ▸ ht

theorem feasible_flip {V : Type*} [Fintype V] [DecidableEq V]
    {A B X : Matrix V V ℝ} (ha : IsAdjMatrix A) (hb : IsAdjMatrix B) (hx : Feasible A B X) :
    Feasible B A Xᵀ := by
  refine ⟨?_, ?_⟩
  · rw [mem_doublyStochastic_iff_sum]
    exact ⟨fun _ _ => nonneg_of_mem_doublyStochastic hx.1,
      sum_col_of_mem_doublyStochastic hx.1, sum_row_of_mem_doublyStochastic hx.1⟩
  · have hh := congrArg Matrix.transpose hx.2
    rw [transpose_mul, transpose_mul, ha.symm, hb.symm] at hh
    exact hh.symm

theorem bound5 {V : Type*} [Fintype V] [DecidableEq V]
    {A B X : Matrix V V ℝ} (ha : IsAdjMatrix A) (hb : IsAdjMatrix B) (hx : Feasible A B X)
    (hopt : ∀ i j, i ≠ j → X i j + X j i ≤ X i i + X j j)
    (f : Fin 5 ↪ V) (a b : BitVec 10)
    (heA : ∀ i j, (decode 5 a.toNat i j : ℝ) = A (f i) (f j))
    (heB : ∀ i j, (decode 5 b.toNat i j : ℝ) = B (f i) (f j))
    (h : fiveActive a b ∨ squareWitness a b) : 3 ≤ offMass X univ := by
  rcases coverage5 a b h with hh | hh
  · exact bound_of_lookup ha hb hx hopt f a b heA heB _ checks5 hh
  · exact bound_of_lookup (X := Xᵀ) hb ha (feasible_flip (X := X) ha hb hx) (fun i j hij => by
        simpa [add_comm] using hopt i j hij) f b a heB heA _ checks5 hh

theorem bound6 {V : Type*} [Fintype V] [DecidableEq V]
    {A B X : Matrix V V ℝ} (ha : IsAdjMatrix A) (hb : IsAdjMatrix B) (hx : Feasible A B X)
    (hopt : ∀ i j, i ≠ j → X i j + X j i ≤ X i i + X j j)
    (f : Fin 6 ↪ V) (a b : BitVec 15)
    (heA : ∀ i j, (decode 6 a.toNat i j : ℝ) = A (f i) (f j))
    (heB : ∀ i j, (decode 6 b.toNat i j : ℝ) = B (f i) (f j))
    (h : centerPattern a b) : 3 ≤ offMass X univ :=
  bound_of_lookup ha hb hx hopt f a b heA heB _ checks6 (coverage6 a b h)

end FractionalDeficit.Local
