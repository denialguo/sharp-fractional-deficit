import FractionalDeficit.Basic

open Matrix Finset
open scoped BigOperators

namespace FractionalDeficit

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem permutation_conjugation_iff (A B : Matrix V V ℝ) (p : Equiv.Perm V) :
    Relabels A B p ↔ (p.permMatrix ℝ)ᵀ * A * p.permMatrix ℝ = B := by
  classical
  have hm (i j : V) : p.permMatrix ℝ i j = if p i = j then 1 else 0 := by
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  have hmul (i j : V) : ((p.permMatrix ℝ)ᵀ * A) i j = A (p.symm i) j := by
    rw [Matrix.mul_apply]
    simp only [transpose_apply, hm, Equiv.apply_eq_iff_eq_symm_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
  have hc (i j : V) : ((p.permMatrix ℝ)ᵀ * A * p.permMatrix ℝ) i j =
      A (p.symm i) (p.symm j) := by
    rw [Matrix.mul_apply]
    simp only [hmul, hm, Equiv.apply_eq_iff_eq_symm_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]
  constructor
  · intro h
    ext i j
    rw [hc]
    simpa using h (p.symm i) (p.symm j)
  · intro h i j
    have h' := congrFun (congrFun h (p i)) (p j)
    rw [hc, p.symm_apply_apply, p.symm_apply_apply] at h'
    exact h'

end FractionalDeficit
