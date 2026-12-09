import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Tactic

open scoped BigOperators
open Matrix

namespace FractionalDeficit

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A feasible fractional isomorphism between two real adjacency matrices. -/
def Feasible (A B X : Matrix V V ℝ) : Prop :=
  X ∈ doublyStochastic ℝ V ∧ A * X = X * B

/-- The adjacency matrices agree after one common permutation of the rows and columns. -/
def Relabels (A B : Matrix V V ℝ) (p : Equiv.Perm V) : Prop :=
  ∀ i j, A i j = B (p i) (p j)

def Isomorphic (A B : Matrix V V ℝ) : Prop :=
  ∃ p : Equiv.Perm V, Relabels A B p

def assignmentWeight (X : Matrix V V ℝ) (p : Equiv.Perm V) : ℝ :=
  ∑ i, X i (p i)

def squareSum (X : Matrix V V ℝ) : ℝ :=
  ∑ i, ∑ j, X i j ^ 2

def deficit (X : Matrix V V ℝ) : ℝ :=
  (Fintype.card V : ℝ) - squareSum X

omit [Fintype V] [DecidableEq V] in
theorem graphIso_iff {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] :
    Isomorphic (G.adjMatrix ℝ) (H.adjMatrix ℝ) ↔ Nonempty (G ≃g H) := by
  classical
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨⟨p, ?_⟩⟩
    intro i j
    specialize hp i j
    by_cases hi : G.Adj i j <;> by_cases hj : H.Adj (p i) (p j) <;>
      simp_all [SimpleGraph.adjMatrix_apply]
  · rintro ⟨p⟩
    exact ⟨p.toEquiv, fun i j => by
      simp [SimpleGraph.adjMatrix_apply, p.map_rel_iff]⟩

private theorem sum_perm_entry (X : Matrix V V ℝ) (p : Equiv.Perm V) :
    (∑ i, ∑ j, X i j * p.permMatrix ℝ i j) = assignmentWeight X p := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, assignmentWeight]

theorem squareSum_le_assignment_of_bound (X : Matrix V V ℝ)
    (hx : X ∈ doublyStochastic ℝ V) (c : ℝ)
    (h : ∀ p, assignmentWeight X p ≤ c) : squareSum X ≤ c := by
  classical
  obtain ⟨w, hw, hsum, hX⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hx
  have he (i j : V) : ∑ p, w p * p.permMatrix ℝ i j = X i j := by
    simpa [Matrix.sum_apply, Matrix.smul_apply] using congrFun (congrFun hX i) j
  calc
    squareSum X = ∑ i, ∑ j, X i j * (∑ p, w p * p.permMatrix ℝ i j) := by
      simp only [he, squareSum, pow_two]
    _ = ∑ p, w p * assignmentWeight X p := by
      simp only [Finset.mul_sum]
      calc
        _ = ∑ i, ∑ p, ∑ j, X i j * (w p * p.permMatrix ℝ i j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ p, ∑ i, ∑ j, X i j * (w p * p.permMatrix ℝ i j) := Finset.sum_comm
        _ = _ := ?_
      apply Finset.sum_congr rfl
      intro p _
      rw [← sum_perm_entry, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ ∑ p, w p * c := Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (h p) (hw p)
    _ = c := by rw [← Finset.sum_mul, hsum, one_mul]

end FractionalDeficit
