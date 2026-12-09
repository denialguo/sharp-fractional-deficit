import FractionalDeficit.Disagreement
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Finset Set MeasureTheory
open scoped BigOperators

namespace FractionalDeficit

variable {V : Type*} [Fintype V]

private noncomputable def indicatorAt (c : ℝ) : ℝ → ℝ :=
  (Set.Iic c).indicator (fun _ => 1)

private theorem int_indicator (c : ℝ) (hc : c ∈ Icc (0 : ℝ) (1/2)) :
    (∫ s in (0 : ℝ)..(1/2), indicatorAt c s) = c := by
  change (∫ s in (0 : ℝ)..(1/2), ({x : ℝ | x ≤ c} : Set ℝ).indicator (fun _ => (1 : ℝ)) s) = c
  rw [intervalIntegral.integral_indicator hc, intervalIntegral.integral_const]
  simp

private theorem indicator_integrable (c : ℝ) :
    IntervalIntegrable (indicatorAt c) volume 0 (1/2) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
  exact intervalIntegrable_const.1.indicator measurableSet_Iic

private noncomputable def rounded (e s : ℝ) : ℝ :=
  indicatorAt (min e (1/2)) s + 1 - indicatorAt (min (1-e) (1/2)) s

private theorem rounded_integrable (e : ℝ) :
    IntervalIntegrable (rounded e) volume 0 (1/2) :=
  ((indicator_integrable _).add intervalIntegrable_const).sub (indicator_integrable _)

private theorem rounded_integral (e : ℝ) (he : 0 ≤ e) (he' : e ≤ 1) :
    (∫ s in (0 : ℝ)..(1/2), rounded e s) = e := by
  simp only [rounded]
  rw [intervalIntegral.integral_sub ((indicator_integrable _).add intervalIntegrable_const)
    (indicator_integrable _)]
  rw [intervalIntegral.integral_add (indicator_integrable _) intervalIntegrable_const,
    int_indicator _ ⟨le_min he (by norm_num), min_le_right _ _⟩,
    int_indicator _ ⟨le_min (by linarith) (by norm_num), min_le_right _ _⟩,
    intervalIntegral.integral_const]
  change min e (1/2) + ((1/2) - 0) * 1 - min (1-e) (1/2) = e
  rcases le_total e (1/2) with h | h
  · rw [min_eq_left h, min_eq_right (by linarith)]
    ring
  · rw [min_eq_right h, min_eq_left (by linarith)]
    ring

private theorem rounded_eq (e s : ℝ) (hs : s ≤ 1/2) :
    rounded e s = (if e < s then (0 : ℕ) else if 1-e < s then 2 else 1 : ℕ) := by
  unfold rounded indicatorAt
  simp only [Set.indicator_apply, Set.mem_Iic, le_min_iff, hs, and_true]
  by_cases h : e < s
  · have hh : s ≤ 1-e := by linarith
    simp [h, hh, not_le.mpr h]
  · by_cases hh : 1-e < s
    · norm_num [h, hh, le_of_not_gt h, not_le.mpr hh]
    · norm_num [h, hh, le_of_not_gt h, le_of_not_gt hh]

/-- Threshold averaging rounds a fractional vertex cover of weight less than
three to a half-integral cover of weight at most five halves. -/
theorem exists_small_half_cover (R : V → V → Prop) (e : V → ℝ)
    (he : ∀ i, 0 ≤ e i) (he' : ∀ i, e i ≤ 1)
    (hR : ∀ i j, R i j → 1 ≤ e i + e j)
    (ht : ∑ i, e i < 3) :
    ∃ w : V → ℕ, (∀ i, w i ≤ 2) ∧ (∀ i j, R i j → 2 ≤ w i + w j) ∧
      ∑ i, w i ≤ 5 := by
  classical
  have hlt : ∃ s ∈ Ioo (0 : ℝ) (1/2), ∑ i, rounded (e i) s < 6 := by
    by_contra! h
    have hmon : (∫ _ in (0 : ℝ)..(1/2), (6 : ℝ)) ≤
        ∫ s in (0 : ℝ)..(1/2), ∑ i, rounded (e i) s := by
      have hi : IntervalIntegrable (fun s => ∑ i, rounded (e i) s) volume 0 (1/2) := by
        rw [show (fun s => ∑ i, rounded (e i) s) = ∑ i, rounded (e i) from
          funext fun s => (Finset.sum_apply s univ (fun i => rounded (e i))).symm]
        exact IntervalIntegrable.sum univ fun i _ => rounded_integrable (e i)
      exact intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num)
        intervalIntegrable_const hi h
    rw [intervalIntegral.integral_finset_sum (fun i _ => rounded_integrable (e i))] at hmon
    simp_rw [rounded_integral _ (he _) (he' _)] at hmon
    norm_num [intervalIntegral.integral_const, smul_eq_mul] at hmon
    linarith
  obtain ⟨s, hs, hsum⟩ := hlt
  let w (i : V) : ℕ := if e i < s then 0 else if 1-e i < s then 2 else 1
  refine ⟨w, ?_, ?_, ?_⟩
  · intro i
    unfold w
    split <;> (try split) <;> omega
  · intro i j hij
    have h := hR i j hij
    have hs' := hs.2
    by_cases hi : e i < s
    · have hj : ¬ e j < s := by linarith
      have hj' : 1-e j < s := by linarith
      simp [w, hi, hj, hj']
    · by_cases hj : e j < s
      · have hi' : 1-e i < s := by linarith
        simp [w, hi, hi', hj]
      · simp only [w, hi, hj, if_false]
        split <;> (try split) <;> omega
  · simp_rw [rounded_eq _ _ hs.2.le] at hsum
    have hsum' : (∑ i, w i : ℝ) < 6 := by
      exact_mod_cast hsum
    exact Nat.le_of_lt_succ (by exact_mod_cast hsum')

end FractionalDeficit
