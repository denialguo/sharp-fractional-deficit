import FractionalDeficit.Basic

open Matrix

namespace FractionalDeficit

private def cycle (i j : Fin 6) : Bool :=
  j.val == (i.val + 1) % 6 || i.val == (j.val + 1) % 6

private def triangles (i j : Fin 6) : Bool :=
  i.val != j.val && i.val / 3 == j.val / 3

private def paired (i j : Fin 6) : Bool := i.val % 3 == j.val % 3

private def matrixOf (f : Fin 6 → Fin 6 → Bool) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun i j => if f i j then 1 else 0

def cycleSix := matrixOf cycle
def twoTriangles := matrixOf triangles

noncomputable def pairing : Matrix (Fin 6) (Fin 6) ℝ :=
  fun i j => if paired i j then 1 / 2 else 0

private theorem binaryAdjacency (f : Fin 6 → Fin 6 → Bool)
    (hs : ∀ i j, f i j = f j i) (hd : ∀ i, f i i = false) :
    IsAdjMatrix (matrixOf f) := by
  constructor
  · intro i j
    unfold matrixOf
    split <;> simp_all
  · ext i j
    simp [matrixOf, hs i j]
  · intro i
    simp [matrixOf, hd]

theorem cycleSix_isAdjMatrix : IsAdjMatrix cycleSix :=
  binaryAdjacency cycle (by decide) (by decide)

theorem twoTriangles_isAdjMatrix : IsAdjMatrix twoTriangles :=
  binaryAdjacency triangles (by decide) (by decide)

theorem example_nonisomorphic : ¬ Isomorphic cycleSix twoTriangles := by
  rintro ⟨p, hp⟩
  have noTriangle : ∀ i j k : Fin 6, ¬ (cycle i j ∧ cycle j k ∧ cycle k i) := by decide
  apply noTriangle (p.symm 0) (p.symm 1) (p.symm 2)
  have h (i j : Fin 6) (ht : triangles i j) : cycle (p.symm i) (p.symm j) := by
    have he := hp (p.symm i) (p.symm j)
    simp [cycleSix, twoTriangles, matrixOf, ht] at he
    simpa using he
  exact ⟨h 0 1 (by decide), h 1 2 (by decide), h 2 0 (by decide)⟩

set_option maxHeartbeats 2500000 in
theorem example_feasible : Feasible cycleSix twoTriangles pairing := by
  constructor
  · rw [mem_doublyStochastic_iff_sum]
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      unfold pairing
      split <;> norm_num
    · intro i
      fin_cases i <;> norm_num [pairing, paired, Fin.sum_univ_succ]
    · intro j
      fin_cases j <;> norm_num [pairing, paired, Fin.sum_univ_succ]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, cycleSix, twoTriangles, matrixOf, cycle, triangles, pairing,
        paired, Fin.sum_univ_succ]

theorem example_deficit : deficit pairing = 3 := by
  norm_num [deficit, squareSum, pairing, paired, Fin.sum_univ_succ]

theorem constant_attained :
    ∃ A B X : Matrix (Fin 6) (Fin 6) ℝ, IsAdjMatrix A ∧ IsAdjMatrix B ∧
      ¬ Isomorphic A B ∧ Feasible A B X ∧ deficit X = 3 :=
  ⟨cycleSix, twoTriangles, pairing, cycleSix_isAdjMatrix, twoTriangles_isAdjMatrix,
    example_nonisomorphic, example_feasible, example_deficit⟩

end FractionalDeficit
