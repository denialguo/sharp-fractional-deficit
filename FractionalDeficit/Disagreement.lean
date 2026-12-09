import FractionalDeficit.Restriction

open Matrix Finset
open scoped BigOperators

namespace FractionalDeficit

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A B X : Matrix V V ℝ}

def degree (A : Matrix V V ℝ) (i : V) : ℝ := ∑ j, A i j

theorem degree_transport (ha : IsAdjMatrix A) (hb : IsAdjMatrix B)
    (hx : Feasible A B X) (i j : V) (hij : 0 < X i j) : degree A i = degree B j := by
  have hm (M : Matrix V V ℝ) : M *ᵥ 1 = degree M := by
    ext k
    simp [mulVec, dotProduct, degree]
  have h1 : X *ᵥ degree B = degree A := by
    rw [← hm, mulVec_mulVec, ← hx.2, ← mulVec_mulVec,
      mulVec_one_of_mem_doublyStochastic hx.1, hm]
  have h2 : Xᵀ *ᵥ degree A = degree B := by
    have ht := congrArg Matrix.transpose hx.2
    rw [transpose_mul, transpose_mul, ha.symm, hb.symm] at ht
    have hxt : Xᵀ *ᵥ 1 = 1 := by
      ext k
      simpa [mulVec, dotProduct] using sum_col_of_mem_doublyStochastic hx.1 k
    rw [← hm, mulVec_mulVec, ht, ← mulVec_mulVec, hxt, hm]
  have hp (k l : V) : 0 ≤ X k l := nonneg_of_mem_doublyStochastic hx.1
  have hs (a b : V → ℝ) :
      (∑ k, ∑ l, X k l * (a k - b l)^2) =
        (∑ k, (a k)^2) + (∑ l, (b l)^2) - 2 * ∑ k, a k * (X *ᵥ b) k := by
    have hu (k l : V) :
        X k l * (a k - b l)^2 = a k^2 * X k l + b l^2 * X k l - 2 * (a k * (X k l * b l)) := by ring
    simp_rw [hu, sum_sub_distrib, sum_add_distrib, ← mul_sum]
    simp_rw [sum_row_of_mem_doublyStochastic hx.1, mul_one]
    rw [show (∑ k, ∑ l, b l ^ 2 * X k l) = ∑ l, (b l)^2 by
      rw [sum_comm]
      simp_rw [← mul_sum, sum_col_of_mem_doublyStochastic hx.1, mul_one]]
    rfl
  have hab : (∑ k, degree A k * (X *ᵥ degree B) k) =
      ∑ l, degree B l * (Xᵀ *ᵥ degree A) l := by
    simp only [mulVec, dotProduct, transpose_apply, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hz : ∑ k, ∑ l, X k l * (degree A k - degree B l)^2 = 0 := by
    rw [hs, h1]
    rw [h1, h2] at hab
    simp only [pow_two]
    linarith
  have hnon (k l : V) : 0 ≤ X k l * (degree A k - degree B l)^2 :=
    mul_nonneg (hp k l) (sq_nonneg _)
  have hi : (∑ l, X i l * (degree A i - degree B l)^2) = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun k _ => sum_nonneg (fun l _ => hnon k l))).mp hz i (mem_univ i)
  have hj := (sum_eq_zero_iff_of_nonneg (fun l _ => hnon i l)).mp hi j (mem_univ j)
  rcases mul_eq_zero.mp hj with h | h
  · linarith
  · exact sub_eq_zero.mp (pow_eq_zero h)

theorem disagreement_cover (ha : IsAdjMatrix A) (hb : IsAdjMatrix B)
    (hx : Feasible A B X) {i j : V} (h : A i j ≠ B i j) :
    1 ≤ (1 - X i i) + (1 - X j j) := by
  have hp (k l : V) : 0 ≤ X k l := nonneg_of_mem_doublyStochastic hx.1
  have lower (C Y : Matrix V V ℝ) (hc : IsAdjMatrix C) (hy : ∀ k l, 0 ≤ Y k l)
      {i j : V} (hij : C i j = 1) : Y j j ≤ (C * Y) i j := by
    rw [Matrix.mul_apply, ← sum_erase_add univ _ (mem_univ j), hij, one_mul]
    have hh : 0 ≤ ∑ l ∈ univ.erase j, C i l * Y l j := by
      apply sum_nonneg
      intro l _
      rcases hc.zero_or_one i l with hl | hl
      · simp [hl]
      · simpa [hl] using hy l j
    linarith
  have upper (C Y : Matrix V V ℝ) (hc : IsAdjMatrix C)
      (hy : Y ∈ doublyStochastic ℝ V) {i j : V} (hij : C i j = 0) :
      (Y * C) i j ≤ 1 - Y i i := by
    rw [Matrix.mul_apply, ← sum_erase_add univ _ (mem_univ i), hij, mul_zero, add_zero]
    have hh : (∑ l ∈ univ.erase i, Y i l * C l j) ≤ ∑ l ∈ univ.erase i, Y i l := by
      apply sum_le_sum
      intro l _
      rcases hc.zero_or_one l j with hl | hl
      · simpa [hl] using (nonneg_of_mem_doublyStochastic hy : 0 ≤ Y i l)
      · simp [hl]
    have he := sum_erase_add univ (Y i) (mem_univ i)
    linarith [sum_row_of_mem_doublyStochastic hy i]
  rcases ha.zero_or_one i j with har | har <;> rcases hb.zero_or_one i j with hbr | hbr
  · exact (h (har.trans hbr.symm)).elim
  · have ht : Feasible B A Xᵀ := by
      refine ⟨?_, ?_⟩
      · rw [mem_doublyStochastic_iff_sum] at *
        exact ⟨fun _ _ => hp _ _, sum_col_of_mem_doublyStochastic hx.1,
          sum_row_of_mem_doublyStochastic hx.1⟩
      · have hh := congrArg Matrix.transpose hx.2
        rw [transpose_mul, transpose_mul, ha.symm, hb.symm] at hh
        exact hh.symm
    have h₁ := lower B Xᵀ hb (fun k l => hp l k) hbr
    have h₂ := upper A Xᵀ ha ht.1 har
    rw [ht.2] at h₁
    change X j j ≤ _ at h₁
    change _ ≤ 1 - X i i at h₂
    linarith
  · have h₁ := lower A X ha hp har
    have h₂ := upper B X hb hx.1 hbr
    rw [hx.2] at h₁
    linarith
  · exact (h (har.trans hbr.symm)).elim

end FractionalDeficit
