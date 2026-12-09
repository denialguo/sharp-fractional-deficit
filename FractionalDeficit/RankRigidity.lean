import FractionalDeficit.SupportClasses
import Mathlib.LinearAlgebra.Matrix.Spectrum

open Matrix Finset

namespace FractionalDeficit

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {X : Matrix V V ℝ}

private theorem transpose_ds (hx : X ∈ doublyStochastic ℝ V) :
    Xᵀ ∈ doublyStochastic ℝ V :=
  mem_doublyStochastic_iff_sum.mpr
    ⟨fun _ _ => nonneg_of_mem_doublyStochastic hx,
      sum_col_of_mem_doublyStochastic hx, sum_row_of_mem_doublyStochastic hx⟩

private theorem abs_eigenvalue_le_one (hx : X ∈ doublyStochastic ℝ V)
    {v : V → ℝ} {t : ℝ} (hv : v ≠ 0) (he : X *ᵥ v = t • v) : |t| ≤ 1 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun k => |v k|) ⟨i,mem_univ i⟩
  have hpos : 0 < |v j| := (abs_pos.mpr hi).trans_le (hj i (mem_univ i))
  have h := congrFun he j
  change (∑ k, X j k * v k) = t * v j at h
  have hle : |t| * |v j| ≤ 1 * |v j| := calc
    _ = |∑ k, X j k * v k| := by rw [h,abs_mul]
    _ ≤ ∑ k, |X j k * v k| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, X j k * |v j| := by
      apply sum_le_sum
      intro k hk
      have hp : 0 ≤ X j k := nonneg_of_mem_doublyStochastic hx
      rw [abs_mul,abs_of_nonneg hp]
      exact mul_le_mul_of_nonneg_left (hj k hk) hp
    _ = _ := by rw [← sum_mul,sum_row_of_mem_doublyStochastic hx]
  exact le_of_mul_le_mul_right hle hpos

omit [DecidableEq V] in
private theorem trace_gram : trace (X * Xᵀ) = squareSum X := by
  simp [trace,Matrix.diag,Matrix.mul_apply,pow_two,squareSum]

private theorem trace_eigenvalues {M : Matrix V V ℝ} (h : M.IsHermitian) :
    trace M = ∑ i, h.eigenvalues i := by
  conv_lhs => rw [h.spectral_theorem,trace_mul_comm,← mul_assoc,
    unitary.coe_star_mul_self,one_mul,trace_diagonal]
  rfl

/-- A doubly stochastic matrix whose rank is at most its squared Frobenius norm
is a partial isometry. -/
theorem partial_isometry_of_rank_le_squareSum (hx : X ∈ doublyStochastic ℝ V)
    (hr : (X.rank : ℝ) ≤ squareSum X) : (X * Xᵀ) * X = X := by
  classical
  let M := X * Xᵀ
  have hmt : M = X * Xᴴ := by rw [conjTranspose_eq_transpose_of_trivial]
  have hm : M.IsHermitian := hmt ▸ isHermitian_mul_conjTranspose_self X
  have hmd : M ∈ doublyStochastic ℝ V := Submonoid.mul_mem _ hx (transpose_ds hx)
  let e := hm.eigenvalues
  have hu (i : V) : e i ≤ 1 :=
    (le_abs_self _).trans (abs_eigenvalue_le_one hmd (hm.eigenvectorBasis.orthonormal.ne_zero i)
      (hm.mulVec_eigenvectorBasis i))
  let s := univ.filter (fun i => e i ≠ 0)
  have hc : M.rank = s.card := by
    rw [hm.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have hs : (s.card : ℝ) ≤ ∑ i ∈ s, e i := by
    have hsum : squareSum X = ∑ i ∈ s, e i := by
      rw [← trace_gram,show X * Xᵀ = M from rfl,trace_eigenvalues hm]
      symm
      apply sum_subset (filter_subset _ _)
      simp [s,e]
    rw [← hsum,← hc]
    exact (Nat.cast_le.mpr (rank_mul_le_left X Xᵀ)).trans hr
  have hzero : ∑ i ∈ s, (1-e i) = 0 := by
    have hle : ∑ i ∈ s, e i ≤ (s.card : ℝ) := by
      simpa using (sum_le_sum (s := s) fun i _ => hu i)
    rw [sum_sub_distrib]
    simp [le_antisymm hle hs]
  have hei (i : V) : e i * e i = e i := by
    by_cases hi : e i = 0
    · simp [hi]
    · have hh := (sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.mpr (hu i))).mp
        hzero i (mem_filter.mpr ⟨mem_univ i,hi⟩)
      have ho : e i = 1 := by linarith
      simp [ho]
  have hproj : M * M = M := by
    have hd := hm.spectral_theorem
    change M = (hm.eigenvectorUnitary : Matrix V V ℝ) * diagonal e *
      star (hm.eigenvectorUnitary : Matrix V V ℝ) at hd
    rw [hd]
    simp only [mul_assoc, ← mul_assoc (star (hm.eigenvectorUnitary : Matrix V V ℝ)),
      unitary.coe_star_mul_self, one_mul, ← mul_assoc (diagonal e), diagonal_mul_diagonal, hei]
  have hsym : Mᵀ = M := by simp [M,transpose_mul]
  let Y := X - M * X
  have hY : Y * Yᵀ = 0 := by
    dsimp only [Y]
    rw [transpose_sub, transpose_mul, hsym, sub_mul, mul_sub, mul_sub]
    change M - X * (Xᵀ * M) - (M * X * Xᵀ - (M * X) * (Xᵀ * M)) = 0
    rw [← mul_assoc X, ← mul_assoc (M * X), mul_assoc M X Xᵀ]
    change M - M * M - (M * M - M * M * M) = 0
    simp [hproj]
  ext i j
  have hrow : ∑ k, (Y i k)^2 = 0 := by
    have h := congrFun (congrFun hY i) i
    simpa [Matrix.mul_apply,pow_two] using h
  have hy := (sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (Y i k))).mp hrow j (mem_univ j)
  have hz := pow_eq_zero hy
  change X i j - (M * X) i j = 0 at hz
  exact (sub_eq_zero.mp hz).symm

/-- A doubly stochastic partial isometry with a positive diagonal is uniform on
each of its support classes. -/
theorem uniform_support_of_partial_isometry (hx : X ∈ doublyStochastic ℝ V)
    (hd : ∀ i, 0 < X i i) (he : (X * Xᵀ) * X = X) (i j : V) :
    X i j = if j ∈ supportClass X i then ((supportClass X i).card : ℝ)⁻¹ else 0 := by
  classical
  have row_eq {i k : V} (h : SupportRelated X i k) (j : V) : X i j = X k j := by
    let a (v : V) : ℝ := X v j
    let b := Xᵀ *ᵥ a
    have hab : X *ᵥ b = a := by
      dsimp only [b]
      rw [mulVec_mulVec]
      ext t
      have ht := congrFun (congrFun he t) j
      simpa [a,Matrix.mul_apply,mulVec,dotProduct] using ht
    induction h with
    | rel i k hk =>
      exact (averaging_transport hx a b hab rfl hk).trans
        (averaging_transport hx a b hab rfl (hd k)).symm
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hrelated (i j : V) : j ∈ supportClass X i ↔ SupportRelated X i j := by
    simp [supportClass]
  have hz (i j : V) (h : ¬ SupportRelated X i j) : X i j = 0 := by
    have hn : 0 ≤ X i j := nonneg_of_mem_doublyStochastic hx
    exact le_antisymm (le_of_not_gt (fun hp => h (.rel _ _ hp))) hn
  by_cases hij : j ∈ supportClass X i
  · have eqclasses : supportClass X i = supportClass X j := by
      ext k
      have h := (hrelated i j).mp hij
      simp only [hrelated]
      exact ⟨fun hk => .trans _ _ _ (.symm _ _ h) hk,fun hk => .trans _ _ _ h hk⟩
    have hcol : ∑ k ∈ supportClass X j, X k j = 1 := by
      rw [← sum_col_of_mem_doublyStochastic hx j]
      apply sum_subset (subset_univ _)
      intro k _ hk
      apply hz
      intro h
      exact hk ((hrelated j k).mpr (.symm _ _ h))
    have hconstant (k : V) (hk : k ∈ supportClass X j) : X k j = X j j :=
      row_eq (.symm _ _ ((hrelated j k).mp hk)) j
    rw [sum_congr rfl hconstant, sum_const, nsmul_eq_mul] at hcol
    rw [if_pos hij, eqclasses, row_eq ((hrelated i j).mp hij) j]
    exact eq_inv_of_mul_eq_one_right hcol
  · rw [if_neg hij]
    exact hz i j (fun h => hij ((hrelated i j).mpr h))

end FractionalDeficit
