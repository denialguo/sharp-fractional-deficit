import FractionalDeficit.Equality
import Mathlib.Data.Fintype.List
import Mathlib.GroupTheory.Perm.List

open Matrix Finset
open scoped BigOperators

namespace FractionalDeficit

variable {V : Type*} [Fintype V] [DecidableEq V]

private def gain (X : Matrix V V ℝ) (z : V) : List V → ℝ
  | [] => 0
  | i :: l => X i (l.getD 0 z) - X i i + gain X z l

omit [Fintype V] [DecidableEq V] in
private theorem gain_append (X : Matrix V V ℝ) (z : V) (u v : List V) :
    gain X z (u ++ v) = gain X (v.getD 0 z) u + gain X z v := by
  induction u with
  | nil => simp [gain]
  | cons i u ih =>
    simp only [List.cons_append, gain, ih]
    have he : (u ++ v).getD 0 z = u.getD 0 (v.getD 0 z) := by cases u <;> simp
    rw [he]
    ring

omit [Fintype V] in
private theorem gain_as_sum (X : Matrix V V ℝ) (z : V) (l : List V)
    (hl : l.Nodup) (p : Equiv.Perm V)
    (hp : ∀ i (hi : i < l.length), p l[i] = l.getD (i+1) z) :
    gain X z l = ∑ i ∈ l.toFinset, (X i (p i) - X i i) := by
  classical
  induction l with
  | nil => simp [gain]
  | cons a l ih =>
    have h0 := hp 0 (by simp)
    have htail (i : ℕ) (hi : i < l.length) : p l[i] = l.getD (i+1) z := by
      simpa only [List.getElem_cons_succ, List.getD_cons_succ] using hp (i+1) (by simpa using hi)
    have hn : a ∉ l.toFinset := by simpa using hl.not_mem
    rw [List.toFinset_cons, sum_insert hn, gain, ih hl.of_cons htail]
    rw [show p a = l.getD 0 z by
      simpa only [List.getElem_cons_zero, List.getD_cons_succ] using h0]

private theorem closed_gain_nonpos (X : Matrix V V ℝ)
    (hmax : ∀ p, assignmentWeight X p ≤ ∑ i, X i i)
    (j : V) (l : List V) (hl : (j :: l).Nodup) :
    gain X j (j :: l) ≤ 0 := by
  let L := j :: l
  let p := L.formPerm
  have hp (i : ℕ) (hi : i < L.length) : p L[i] = L.getD (i+1) j := by
    by_cases h : i+1 < L.length
    · exact (List.formPerm_apply_lt_getElem L hl i h).trans
        (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some])
    · have he : i = l.length := by simp [L] at hi h; omega
      subst i
      have hg : L.getD (l.length+1) j = j := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show L.length ≤ l.length+1 by simp [L]), Option.getD_none]
      rw [hg]
      exact List.formPerm_apply_getElem_length j l
  rw [gain_as_sum X j L hl p hp]
  have h := hmax p
  unfold assignmentWeight at h
  have hs : (∑ i, (X i (p i) - X i i)) ≤ 0 := by
    rw [sum_sub_distrib]
    exact sub_nonpos.mpr h
  have hz : (∑ i ∈ univ \ L.toFinset, (X i (p i) - X i i)) = 0 := by
    apply sum_eq_zero
    intro i hi
    have hn : i ∉ L := by simpa using (mem_sdiff.mp hi).2
    simp [p, List.formPerm_apply_of_not_mem hn]
  rw [← sum_sdiff (subset_univ L.toFinset), hz, zero_add] at hs
  exact hs

/-- If the diagonal is a maximum assignment, shortest-path potentials give
a dual row and column cover with equality along the diagonal. -/
theorem assignment_dual_potentials (X : Matrix V V ℝ)
    (hn : ∀ i j, 0 ≤ X i j)
    (hmax : ∀ p, assignmentWeight X p ≤ ∑ i, X i i) :
    ∃ u v : V → ℝ, (∀ i, 0 ≤ u i) ∧ (∀ j, 0 ≤ v j) ∧
      (∀ i j, X i j ≤ u i + v j) ∧ (∀ i, X i i = u i + v i) := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨0,0,fun i => isEmptyElim i,fun i => isEmptyElim i,
      fun i => isEmptyElim i,fun i => isEmptyElim i⟩
  let paths (z : V) : Finset { l : List V // l.Nodup } :=
    univ.filter fun l => z ∉ l.val
  have hpaths (z : V) : (paths z).Nonempty := ⟨⟨[],by simp⟩,by simp [paths]⟩
  choose l hl hopt using fun z => exists_max_image (paths z) (fun l => gain X z l.val) (hpaths z)
  let v (z : V) := gain X z (l z).val
  have hstep (i j : V) : v i + X i j - X i i ≤ v j := by
    let L := (l i).val ++ [i]
    have hL : L.Nodup := List.nodup_append.mpr ⟨(l i).property, by simp,
      by simpa [paths] using (mem_filter.mp (hl i)).2⟩
    have he : gain X j L = v i + X i j - X i i := by
      rw [gain_append]
      simp [gain, v]
      ring
    by_cases hj : j ∈ L
    · obtain ⟨pre,post,h⟩ := List.append_of_mem hj
      have hpre : pre.Nodup := (List.nodup_append.mp (h ▸ hL)).1
      have hpost : (j :: post).Nodup := (List.nodup_append.mp (h ▸ hL)).2.1
      have hpre' : j ∉ pre := by
        have hdis := (List.nodup_append.mp (h ▸ hL)).2.2
        intro hmem
        exact hdis hmem (by simp)
      have hb := hopt j ⟨pre,hpre⟩ (by simp [paths,hpre'])
      rw [← he, h, gain_append]
      simpa [v] using add_le_add hb (closed_gain_nonpos X hmax j post hpost)
    · rw [← he]
      exact hopt j ⟨L,hL⟩ (by simp [paths,hj])
  obtain ⟨j,_,hj⟩ := exists_min_image univ v ⟨hV.some,mem_univ _⟩
  refine ⟨fun i => X i i - v i + v j, fun i => v i - v j, ?_, ?_, ?_, ?_⟩
  · intro i
    change 0 ≤ X i i - v i + v j
    linarith [hstep i j, hn i j]
  · exact fun i => sub_nonneg.mpr (hj i (mem_univ _))
  · intro i k
    change X i k ≤ (X i i - v i + v j) + (v k - v j)
    linarith [hstep i k]
  · intro i
    ring

private theorem support_card_lower (f : V → ℝ) (i : V)
    (hn : ∀ j, 0 ≤ f j) (hs : ∑ j, f j = 1) (hi : 0 < f i) :
    1 + (if f i ≠ 1 then 1 else 0) ≤ (univ.filter (fun j => 0 < f j)).card := by
  classical
  let S := univ.filter fun j => 0 < f j
  have hiS : i ∈ S := by simp [S,hi]
  by_cases h : f i = 1
  · simpa [h] using card_pos.mpr ⟨i,hiS⟩
  · obtain ⟨j, hj, hp⟩ : ∃ j, j ≠ i ∧ 0 < f j := by
      by_contra! hh
      have hz : ∑ j ∈ univ.erase i, f j = 0 := by
        apply sum_eq_zero
        intro j hj
        exact le_antisymm (hh j (ne_of_mem_erase hj)) (hn j)
      rw [← sum_erase_add univ f (mem_univ i), hz, zero_add] at hs
      exact h hs
    have hjS : j ∈ S := by simp [S,hp]
    have hle : ({i,j} : Finset V) ⊆ S := by simp [insert_subset_iff,hiS,hjS]
    simpa [h, card_pair (Ne.symm hj)] using card_le_card hle

/-- At saturation, the number of mixed rows is at most twice the deficit.
The diagonal is taken along a supported maximum assignment. -/
theorem mixed_rows_bound_of_diagonal_saturation (X : Matrix V V ℝ)
    (hx : X ∈ doublyStochastic ℝ V) (hd : ∀ i, 0 < X i i)
    (hmax : ∀ p, assignmentWeight X p ≤ ∑ i, X i i)
    (hD : (∑ i, X i i) = squareSum X) :
    (((univ.filter fun i => X i i ≠ 1).card : ℕ) : ℝ) ≤ 2 * deficit X := by
  classical
  have hn (i j : V) : 0 ≤ X i j := nonneg_of_mem_doublyStochastic hx
  obtain ⟨u,v,hu,hv,hle,he⟩ := assignment_dual_potentials X hn hmax
  have hslack : ∑ i, ∑ j, X i j * (u i + v j - X i j) = 0 := by
    simp_rw [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
    have hrow : (∑ i, ∑ j, X i j * u i) = ∑ i, u i := by
      simp_rw [← sum_mul, sum_row_of_mem_doublyStochastic hx, one_mul]
    have hcol : (∑ i, ∑ j, X i j * v j) = ∑ j, v j := by
      rw [sum_comm]
      simp_rw [← sum_mul, sum_col_of_mem_doublyStochastic hx, one_mul]
    rw [hrow,hcol,← sum_add_distrib]
    simp_rw [← he, hD, squareSum, pow_two, sub_self]
  have hnon (i j : V) : 0 ≤ X i j * (u i + v j - X i j) :=
    mul_nonneg (hn i j) (sub_nonneg.mpr (hle i j))
  have hpos (i j : V) (hp : 0 < X i j) : X i j = u i + v j := by
    have hz := (sum_eq_zero_iff_of_nonneg
      (fun i _ => sum_nonneg fun j _ => hnon i j)).mp hslack i (mem_univ _)
    have hz' := (sum_eq_zero_iff_of_nonneg (fun j _ => hnon i j)).mp hz j (mem_univ _)
    rcases mul_eq_zero.mp hz' with h | h
    · linarith
    · linarith
  let M : Finset V := univ.filter fun i => X i i ≠ 1
  let row (i : V) : ℝ := ∑ j, if 0 < X i j then u i else 0
  let col (j : V) : ℝ := ∑ i, if 0 < X i j then v j else 0
  have hpoint (i j : V) :
      (if 0 < X i j then u i else 0) + (if 0 < X i j then v j else 0) = X i j := by
    by_cases hp : 0 < X i j
    · simpa only [if_pos hp] using (hpos i j hp).symm
    · simp [hp, le_antisymm (le_of_not_gt hp) (hn i j)]
  have hall : (∑ i, row i) + ∑ j, col j = Fintype.card V := by
    unfold row col
    rw [sum_comm (f := fun i j => if 0 < X j i then v i else 0)]
    simp_rw [← sum_add_distrib, hpoint, sum_row_of_mem_doublyStochastic hx]
    simp
  have hr (i : V) : u i + (if X i i ≠ 1 then u i else 0) ≤ row i := by
    have hh := support_card_lower (X i) i (hn i) (sum_row_of_mem_doublyStochastic hx i) (hd i)
    have hh' : ((1 + (if X i i ≠ 1 then 1 else 0) : ℕ) : ℝ) ≤
        ((univ.filter (fun j => 0 < X i j)).card : ℝ) := by exact_mod_cast hh
    unfold row
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hw := mul_le_mul_of_nonneg_right hh' (hu i)
    by_cases h : X i i ≠ 1
    · rw [if_pos h] at hw ⊢
      norm_num at hw
      linarith
    · rw [if_neg h] at hw ⊢
      norm_num at hw
      linarith
  have hc (j : V) : v j + (if X j j ≠ 1 then v j else 0) ≤ col j := by
    have hh := support_card_lower (fun i => X i j) j (fun i => hn i j)
      (sum_col_of_mem_doublyStochastic hx j) (hd j)
    have hh' : ((1 + (if X j j ≠ 1 then 1 else 0) : ℕ) : ℝ) ≤
        ((univ.filter (fun i => 0 < X i j)).card : ℝ) := by exact_mod_cast hh
    unfold col
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hw := mul_le_mul_of_nonneg_right hh' (hv j)
    by_cases h : X j j ≠ 1
    · rw [if_pos h] at hw ⊢
      norm_num at hw
      linarith
    · rw [if_neg h] at hw ⊢
      norm_num at hw
      linarith
  have hmix : (∑ i, X i i) + (∑ i ∈ M, X i i) ≤ Fintype.card V := by
    have hg := (add_le_add (sum_le_sum fun i _ => hr i)
      (sum_le_sum fun j _ => hc j)).trans_eq hall
    simp only [sum_add_distrib, ← sum_filter] at hg
    change (∑ i, u i) + (∑ i ∈ M, u i) + ((∑ i, v i) + ∑ i ∈ M, v i) ≤ _ at hg
    simp only [he, sum_add_distrib]
    linarith
  have hpure : (∑ i ∈ univ \ M, X i i) = ((univ \ M).card : ℝ) := by
    calc
      _ = ∑ _i ∈ univ \ M, (1 : ℝ) := sum_congr rfl (fun i hi => by
        have hh := (mem_sdiff.mp hi).2
        simpa [M] using hh)
      _ = _ := by simp
  have hpart := sum_sdiff (s₁ := M) (s₂ := univ) (f := fun i => X i i) (subset_univ M)
  rw [hpure, card_sdiff (subset_univ M), card_univ, Nat.cast_sub (card_le_univ M)] at hpart
  change (M.card : ℝ) ≤ 2 * deficit X
  rw [deficit, ← hD]
  linarith

end FractionalDeficit
