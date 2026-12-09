import FractionalDeficit.Local

open Matrix Finset
open scoped BigOperators

namespace FractionalDeficit.Local

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A B X : Matrix V V ℝ} {k : ℕ}

/-- Mass outside the chosen diagonal, counted row by row. -/
def offMass (X : Matrix V V ℝ) (s : Finset V) : ℝ :=
  ∑ i ∈ s, (1 - X i i)

def point (X : Matrix V V ℝ) (f : Fin k ↪ V) : Point k
  | none => offMass X (univ \ univ.image f)
  | some (i,j) => X (f i) (f j)

theorem point_nonneg (hx : X ∈ doublyStochastic ℝ V) (f : Fin k ↪ V) :
    ∀ v, 0 ≤ point X f v := by
  rintro (_ | ⟨i,j⟩)
  · exact sum_nonneg fun i _ => sub_nonneg.mpr (le_one_of_mem_doublyStochastic hx)
  · exact nonneg_of_mem_doublyStochastic hx

omit [Fintype V] in
private theorem sum_image_embed (f : Fin k ↪ V) (g : V → ℝ) :
    (∑ x ∈ univ.image f, g x) = ∑ i, g (f i) :=
  sum_image fun _ _ _ _ h => f.injective h

theorem restriction_objective (f : Fin k ↪ V) :
    (k : ℝ) + evaluate (objective k) (point X f) = offMass X univ := by
  simp only [objective_eq, evaluate_sub, evaluate_sum, t, y, evaluate_unit, point]
  unfold offMass
  rw [← sum_image_embed f (fun i => X i i)]
  have hc : ((univ.image f).card : ℝ) = k := by
    rw [card_image_of_injective univ f.injective, card_univ, Fintype.card_fin]
  rw [← sum_sdiff (subset_univ (univ.image f))]
  rw [sum_sub_distrib (s := univ.image f), sum_const, nsmul_eq_mul, mul_one, hc]
  ring

omit [Fintype V] [DecidableEq V] in
private theorem dot_le_sum {s : Finset V} {f g : V → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, g i ≤ 1) :
    (∑ i ∈ s, f i * g i) ≤ ∑ i ∈ s, f i :=
  sum_le_sum fun i _ => by simpa using mul_le_mul_of_nonneg_left (hg i) (hf i)

omit [Fintype V] [DecidableEq V] in
private theorem binary_nonneg_one (h : IsAdjMatrix A) (i j : V) :
    0 ≤ A i j ∧ A i j ≤ 1 := by
  rcases h.zero_or_one i j with h | h <;> rw [h] <;> norm_num

theorem restriction_constraints (ha : IsAdjMatrix A) (hb : IsAdjMatrix B)
    (hx : Feasible A B X) (hopt : ∀ i j, i ≠ j → X i j + X j i ≤ X i i + X j j)
    (f : Fin k ↪ V) (C E : Matrix (Fin k) (Fin k) ℤ)
    (hc : ∀ i j, (C i j : ℝ) = A (f i) (f j)) (he : ∀ i j, (E i j : ℝ) = B (f i) (f j)) :
    ∀ r ∈ constraints C E, evaluate r.1 (point X f) ≤ r.2 := by
  classical
  let F : Finset V := univ.image f
  let R : Finset V := univ \ F
  have hp (i j : V) : 0 ≤ X i j := nonneg_of_mem_doublyStochastic hx.1
  have hrow (i : V) : (∑ j ∈ R, X i j) + ∑ j ∈ F, X i j = 1 :=
    (sum_sdiff (subset_univ F)).trans (sum_row_of_mem_doublyStochastic hx.1 i)
  have hcol (j : V) : (∑ i ∈ R, X i j) + ∑ i ∈ F, X i j = 1 :=
    (sum_sdiff (subset_univ F)).trans (sum_col_of_mem_doublyStochastic hx.1 j)
  have hmr (i : Fin k) : evaluate (row i) (point X f) = ∑ j ∈ F, X (f i) j := by
    simp [row_eq, y, point, F, sum_image_embed]
  have hmc (j : Fin k) : evaluate (column j) (point X f) = ∑ i ∈ F, X i (f j) := by
    simp [column_eq, y, point, F, sum_image_embed]
  have hdiff (i j : Fin k) :
      evaluate (diff C E i j) (point X f) =
        (∑ s ∈ F, A (f i) s * X s (f j)) - ∑ s ∈ F, X (f i) s * B s (f j) := by
    simp only [diff_eq, evaluate_sum, evaluate_sub, evaluate_smul, y, evaluate_unit, point,
      hc, he, sum_sub_distrib, F, sum_image_embed]
    congr 1
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have heq (i j : Fin k) :
      evaluate (diff C E i j) (point X f) =
        (∑ s ∈ R, X (f i) s * B s (f j)) - ∑ s ∈ R, A (f i) s * X s (f j) := by
    rw [hdiff]
    have hh := congrFun (congrFun hx.2 (f i)) (f j)
    simp only [Matrix.mul_apply] at hh
    rw [← sum_sdiff (subset_univ F), ← sum_sdiff (subset_univ F)] at hh
    linarith
  intro r hr
  simp only [constraints, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_map, List.mem_filter, decide_eq_true_eq] at hr
  rcases hr with ((⟨i, _, rfl | rfl⟩ | rfl) | ⟨⟨i,j⟩, _, rfl | rfl⟩) | ⟨⟨i,j⟩, ⟨_, hij⟩, rfl⟩
  · simp only [hmr, Int.cast_one]
    linarith [hrow (f i), sum_nonneg (s := R) (fun j _ => hp (f i) j)]
  · simp only [hmc, Int.cast_one]
    linarith [hcol (f i), sum_nonneg (s := R) (fun j _ => hp j (f i))]
  · have hm (i : V) (hi : i ∈ R) : (∑ j ∈ F, X i j) ≤ 1 - X i i := by
      have hin : i ∉ F := (mem_sdiff.mp hi).2
      have hs : F ⊆ univ.erase i := by simp [subset_erase, hin]
      have hle := sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => hp i j)
      have hex := sum_erase_add univ (X i) (mem_univ i)
      linarith [sum_row_of_mem_doublyStochastic hx.1 i]
    have htot : (∑ j ∈ F, ∑ i ∈ F, X i j) + offMass X R ≥ k := by
      have hl := sum_le_sum (s := R) hm
      rw [sum_comm] at hl
      have hs : (∑ j ∈ F, ((∑ i ∈ R, X i j) + ∑ i ∈ F, X i j)) = ∑ _j ∈ F, (1 : ℝ) :=
        sum_congr rfl (fun j _ => hcol j)
      rw [sum_add_distrib] at hs
      simp only [sum_const, nsmul_eq_mul, mul_one, F, card_image_of_injective _ f.injective,
        card_univ, Fintype.card_fin] at hs
      dsimp [offMass] at hl ⊢
      linarith
    simp only [evaluate, Int.cast_neg, Int.cast_one, neg_mul, one_mul, sum_neg_distrib,
      Fintype.sum_option, point, Fintype.sum_prod_type, Int.cast_natCast]
    have hid : (∑ i, ∑ j, X (f i) (f j)) = ∑ i ∈ F, ∑ j ∈ F, X i j := by
      simp [F, sum_image_embed]
    rw [hid]
    change -(offMass X R + _) ≤ _
    linarith [show (∑ j ∈ F, ∑ i ∈ F, X i j) = ∑ i ∈ F, ∑ j ∈ F, X i j from sum_comm]
  · simp only [evaluate_add, heq, hmr, Int.cast_one]
    have hh := dot_le_sum (s := R) (hp (f i)) (fun s => (binary_nonneg_one hb s (f j)).2)
    have hl := sum_nonneg (s := R) (fun s _ => mul_nonneg (binary_nonneg_one ha (f i) s).1 (hp s (f j)))
    linarith [hrow (f i)]
  · simp only [evaluate_add, evaluate_neg, heq, hmc, Int.cast_one]
    have hh := dot_le_sum (s := R) (fun s => hp s (f j)) (fun s => (binary_nonneg_one ha (f i) s).2)
    have hl := sum_nonneg (s := R) (fun s _ => mul_nonneg (hp (f i) s) (binary_nonneg_one hb s (f j)).1)
    simp_rw [mul_comm (X _ _) (A _ _)] at hh
    linarith [hcol (f j)]
  · simpa [swap, y, point, sub_le_iff_le_add, add_assoc, add_comm, add_left_comm] using
      hopt (f i) (f j) (fun h => (ne_of_lt hij) (f.injective h))

end FractionalDeficit.Local
