import FractionalDeficit.Cover
import FractionalDeficit.Alignment

open Matrix Finset
open scoped BigOperators

namespace FractionalDeficit

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A B : Matrix V V ℝ}

def active (A B : Matrix V V ℝ) [DecidableRel (fun i j => A i j ≠ B i j)] : Finset V :=
  univ.filter fun i => ∃ j, A i j ≠ B i j

omit [Fintype V] [DecidableEq V] in
private lemma abs_sign (ha : IsAdjMatrix A) (hb : IsAdjMatrix B) (i j : V) :
    A i j - B i j = -1 ∨ A i j - B i j = 0 ∨ A i j - B i j = 1 := by
  rcases ha.zero_or_one i j with h | h <;> rcases hb.zero_or_one i j with g | g <;>
    norm_num [h, g]

private theorem opposite_neighbor (ha : IsAdjMatrix A) (hb : IsAdjMatrix B)
    (hd : ∀ i, degree A i = degree B i) {i j : V} (hij : A i j ≠ B i j) :
    ∃ k, A i k - B i k = -(A i j - B i j) := by
  classical
  have hsum : ∑ k, (A i k - B i k) = 0 := by
    rw [sum_sub_distrib]
    exact sub_eq_zero.mpr (hd _)
  by_contra! hh
  rcases abs_sign ha hb i j with h | h | h
  · have hn (k : V) : A i k - B i k ≤ 0 := by
      rcases abs_sign ha hb i k with hk | hk | hk
      · linarith
      · linarith
      · exact (hh k (by linarith)).elim
    have hle := sum_nonpos (s := univ.erase j) (fun k _ => hn k)
    rw [← sum_erase_add univ (fun k => A i k - B i k) (mem_univ j)] at hsum
    linarith
  · exact hij (sub_eq_zero.mp h)
  · have hn (k : V) : 0 ≤ A i k - B i k := by
      rcases abs_sign ha hb i k with hk | hk | hk
      · exact (hh k (by linarith)).elim
      · linarith
      · linarith
    have hle := sum_nonneg (s := univ.erase j) (fun k _ => hn k)
    rw [← sum_erase_add univ (fun k => A i k - B i k) (mem_univ j)] at hsum
    linarith

theorem active_card_ge_four (ha : IsAdjMatrix A) (hb : IsAdjMatrix B)
    (hd : ∀ i, degree A i = degree B i) (hne : A ≠ B)
    [DecidableRel (fun i j => A i j ≠ B i j)] : 4 ≤ (active A B).card := by
  classical
  have hs (i j : V) : A j i - B j i = A i j - B i j :=
    congrArg₂ (· - ·) (ha.symm.apply i j) (hb.symm.apply i j)
  have hm {i j : V} (h : A i j - B i j ≠ 0) : i ∈ active A B :=
    mem_filter.mpr ⟨mem_univ _, j, sub_ne_zero.mp h⟩
  have hn {i j : V} (h : A i j - B i j ≠ 0) : i ≠ j := by
    rintro rfl
    exact h (by simp [ha.apply_diag, hb.apply_diag])
  obtain ⟨i, j, hij⟩ : ∃ i j, A i j ≠ B i j := by
    by_contra! h
    exact hne (ext h)
  have hij' := sub_ne_zero.mpr hij
  have hji : A j i ≠ B j i := sub_ne_zero.mp (by rwa [hs])
  obtain ⟨k, hk⟩ := opposite_neighbor ha hb hd hij
  obtain ⟨l, hl⟩ := opposite_neighbor ha hb hd hji
  have hki : k ≠ i := Ne.symm (hn (by rw [hk]; exact neg_ne_zero.mpr hij'))
  have hkj : k ≠ j := by
    rintro rfl
    exact hij' (by linarith)
  have hlj : l ≠ j := Ne.symm (hn (by rw [hl, hs]; exact neg_ne_zero.mpr hij'))
  have hli : l ≠ i := by
    intro he
    rw [he, hs i j] at hl
    exact hij' (by linarith)
  have hkact : k ∈ active A B := hm (by rw [hs, hk]; exact neg_ne_zero.mpr hij')
  have hlact : l ∈ active A B := hm (by rw [hs, hl, hs]; exact neg_ne_zero.mpr hij')
  have hia := hm hij'
  have hja := hm (sub_ne_zero.mpr hji)
  have hneq := hn hij'
  by_cases hkl : k = l
  · subst l
    obtain ⟨r, hr⟩ := opposite_neighbor ha hb hd
      (show A k i ≠ B k i from sub_ne_zero.mp (by rw [hs, hk]; exact neg_ne_zero.mpr hij'))
    have hri : r ≠ i := by
      intro he
      rw [he, hs i k, hk] at hr
      exact hij' (by linarith)
    have hrj : r ≠ j := by
      intro he
      rw [he, hs j k, hs i k, hl, hs i j, hk] at hr
      exact hij' (by linarith)
    have hrk : r ≠ k := Ne.symm (hn (by rw [hr, hs, hk, neg_neg]; exact hij'))
    have hra : r ∈ active A B := hm (by rw [hs, hr, hs, hk, neg_neg]; exact hij')
    have hle : ({i,j,k,r} : Finset V) ⊆ active A B := by
      simp [insert_subset_iff, hia, hja, hkact, hra]
    simpa [card_insert_of_not_mem, hneq, hki, hkj, hri, hrj, hrk, Ne.symm hki, Ne.symm hkj,
      Ne.symm hri, Ne.symm hrj, Ne.symm hrk] using card_le_card hle
  · have hle : ({i,j,k,l} : Finset V) ⊆ active A B := by
      simp [insert_subset_iff, hia, hja, hkact, hlact]
    simpa [card_insert_of_not_mem, hneq, hki, hkj, hli, hlj, hkl, Ne.symm hki, Ne.symm hkj,
      Ne.symm hli, Ne.symm hlj] using card_le_card hle

/-- If a balanced disagreement graph with a small half-integral cover has more
than five active vertices, its two centers have two leaves of each orientation. -/
theorem exists_centers (ha : IsAdjMatrix A) (hb : IsAdjMatrix B)
    (hd : ∀ i, degree A i = degree B i)
    [DecidableRel (fun i j => A i j ≠ B i j)]
    (hc : 5 < (active A B).card)
    (w : V → ℕ) (hw : ∀ i, w i ≤ 2)
    (hcover : ∀ i j, A i j ≠ B i j → 2 ≤ w i + w j) (hsum : ∑ i, w i ≤ 5) :
    ∃ p r : V, p ≠ r ∧ A p r = B p r ∧
      ∃ P N : Finset V, 2 ≤ P.card ∧ 2 ≤ N.card ∧ Disjoint P N ∧
        (∀ i ∈ P, i ≠ p ∧ i ≠ r ∧ A p i = 1 ∧ B p i = 0 ∧ A r i = 0 ∧ B r i = 1) ∧
        (∀ i ∈ N, i ≠ p ∧ i ≠ r ∧ A p i = 0 ∧ B p i = 1 ∧ A r i = 1 ∧ B r i = 0) ∧
        ∀ i ∈ P ∪ N, ∀ j ∈ P ∪ N, A i j = B i j := by
  classical
  let H := univ.filter fun i => w i = 2
  let Pos := univ.filter fun i => 0 < w i
  have hbudget (s : Finset V) : ∑ i ∈ s, w i ≤ 5 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun _ _ _ => Nat.zero_le _)).trans hsum
  have hH : H.card ≤ 2 := by
    have h := hbudget H
    have hh : ∑ i ∈ H, w i = H.card * 2 := by
      calc
        _ = ∑ _i ∈ H, (2 : ℕ) := sum_congr rfl (fun i hi => (mem_filter.mp hi).2)
        _ = _ := by simp [nsmul_eq_mul]
    omega
  have hPos : Pos.card ≤ 5 := by
    have h := hbudget Pos
    have h' : Pos.card ≤ ∑ i ∈ Pos, w i := by
      simpa using Pos.card_nsmul_le_sum w 1 (fun i hi => (mem_filter.mp hi).2)
    exact h'.trans h
  have hsymm (i j : V) : A j i - B j i = A i j - B i j :=
    congrArg₂ (· - ·) (ha.symm.apply i j) (hb.symm.apply i j)
  obtain ⟨i, hi, hiz⟩ : ∃ i ∈ active A B, w i = 0 := by
    by_contra! hh
    · have hle : active A B ⊆ Pos := by
        intro i hi
        exact mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero (hh i hi)⟩
      have := card_le_card hle
      omega
  obtain ⟨j, hj⟩ := (mem_filter.mp hi).2
  obtain ⟨k, hk⟩ := opposite_neighbor ha hb hd hj
  have hjk : j ≠ k := by
    rintro rfl
    exact hj (sub_eq_zero.mp (by linarith))
  have hk' : A i k ≠ B i k := sub_ne_zero.mp (by rw [hk]; exact neg_ne_zero.mpr (sub_ne_zero.mpr hj))
  have hjH : j ∈ H := mem_filter.mpr ⟨mem_univ _, by have := hcover i j hj; have := hw j; omega⟩
  have hkH : k ∈ H := mem_filter.mpr ⟨mem_univ _, by have := hcover i k hk'; have := hw k; omega⟩
  have hpH : {j,k} ⊆ H := by simp [insert_subset_iff, hjH, hkH]
  have hcard : H.card = 2 := by
    have hle := card_le_card hpH
    rw [card_pair hjk] at hle
    omega
  obtain ⟨p,r,hpr,hcent⟩ := card_eq_two.mp hcard
  have hp2 : w p = 2 := (mem_filter.mp (show p ∈ H by simp [hcent])).2
  have hr2 : w r = 2 := (mem_filter.mp (show r ∈ H by simp [hcent])).2
  have hout (i j : V) (hi : i ≠ p) (hi' : i ≠ r) (hj : j ≠ p) (hj' : j ≠ r) :
      A i j = B i j := by
    by_cases hij : i = j
    · subst j
      simp [ha.apply_diag, hb.apply_diag]
    by_contra hn
    have hh := hcover i j hn
    have hb := hbudget {p,r,i,j}
    simp [sum_insert, hpr, hi, hi', hj, hj', hij, Ne.symm hi, Ne.symm hi',
      Ne.symm hj, Ne.symm hj', hp2, hr2] at hb
    omega
  have hopp (i : V) (hi : i ≠ p) (hir : i ≠ r) :
      (A p i - B p i) + (A r i - B r i) = 0 := by
    by_cases h : A i p = B i p
    · by_cases h' : A i r = B i r
      · rw [hsymm i p, hsymm i r, h, h']; ring
      · obtain ⟨k, hk⟩ := opposite_neighbor ha hb hd h'
        have hne : A i k ≠ B i k :=
          sub_ne_zero.mp (by rw [hk]; exact neg_ne_zero.mpr (sub_ne_zero.mpr h'))
        by_cases hkp : k = p
        · exact (hne (hkp ▸ h)).elim
        by_cases hkr : k = r
        · subst k
          exact (h' (sub_eq_zero.mp (by linarith))).elim
        exact (hne (hout i k hi hir hkp hkr)).elim
    · obtain ⟨k, hk⟩ := opposite_neighbor ha hb hd h
      have hne : A i k ≠ B i k :=
        sub_ne_zero.mp (by rw [hk]; exact neg_ne_zero.mpr (sub_ne_zero.mpr h))
      by_cases hkp : k = p
      · subst k
        exact (h (sub_eq_zero.mp (by linarith))).elim
      by_cases hkr : k = r
      · subst k
        rw [hsymm i p, hsymm i r]
        linarith
      exact (hne (hout i k hi hir hkp hkr)).elim
  have hzeros (a : V) : ∑ i, (A a i - B a i) = 0 := by
    rw [sum_sub_distrib]
    exact sub_eq_zero.mpr (hd _)
  have hsumOpp : (∑ i, ((A p i - B p i) + (A r i - B r i))) = 0 := by simp [sum_add_distrib, hzeros]
  have hce : A p r = B p r := by
    have hrest : (∑ i ∈ univ \ {p,r}, ((A p i - B p i) + (A r i - B r i))) = 0 := by
      apply sum_eq_zero
      intro i hi
      have hh := (mem_sdiff.mp hi).2
      simp only [mem_insert, mem_singleton, not_or] at hh
      exact hopp i hh.1 hh.2
    rw [← sum_sdiff (subset_univ ({p,r} : Finset V)), hrest, zero_add] at hsumOpp
    simp [hpr, ha.apply_diag, hb.apply_diag, hsymm p r] at hsumOpp
    linarith
  let P := univ.filter fun i => A p i - B p i = 1
  let N := univ.filter fun i => A p i - B p i = -1
  have hdet (i : V) (h : A p i - B p i ≠ 0) : i ≠ p ∧ i ≠ r := by
    constructor
    · rintro rfl
      exact h (by simp [ha.apply_diag, hb.apply_diag])
    · rintro rfl
      exact h (by rw [hce, sub_self])
  have hPN : Disjoint P N := by
    rw [disjoint_left]
    intro i hi hn
    have h₁ := (mem_filter.mp hi).2
    have h₂ := (mem_filter.mp hn).2
    change A p i - B p i = 1 at h₁
    change A p i - B p i = -1 at h₂
    linarith
  have hPNcard : P.card = N.card := by
    have hval (i : V) : A p i - B p i =
        (if i ∈ P then (1 : ℝ) else 0) - (if i ∈ N then 1 else 0) := by
      rcases abs_sign ha hb p i with h | h | h <;> norm_num [P, N, h]
    have ht := hzeros p
    simp_rw [hval, sum_sub_distrib] at ht
    simp [sum_ite, filter_mem_eq_inter, nsmul_eq_mul] at ht
    exact_mod_cast (sub_eq_zero.mp ht)
  have hAS : active A B ⊆ {p,r} ∪ (P ∪ N) := by
    intro i hi
    by_cases hip : i = p
    · simp [hip]
    by_cases hir : i = r
    · simp [hir]
    obtain ⟨j, hj⟩ := (mem_filter.mp hi).2
    have hh : A p i - B p i ≠ 0 := by
      intro hn
      by_cases hjp : j = p
      · subst j
        exact hj (sub_eq_zero.mp (by rwa [hsymm]))
      by_cases hjr : j = r
      · subst j
        have h := hopp i hip hir
        rw [hsymm i r, hn, zero_add] at h
        exact hj (sub_eq_zero.mp h)
      exact hj (hout i j hip hir hjp hjr)
    rcases abs_sign ha hb p i with h | h | h
    · simp [N, h]
    · exact (hh h).elim
    · simp [P, h]
  have hP : 2 ≤ P.card := by
    have h := card_le_card hAS
    have h' := card_union_le ({p,r} : Finset V) (P ∪ N)
    have h'' := card_union_le P N
    rw [card_pair hpr] at h'
    omega
  refine ⟨p,r,hpr,hce,P,N,hP,hPNcard ▸ hP,hPN,?_,?_,?_⟩
  · intro i hi
    have h₁ : A p i - B p i = 1 := (mem_filter.mp hi).2
    have hdet := hdet i (by linarith)
    have h₂ := hopp i hdet.1 hdet.2
    refine ⟨hdet.1,hdet.2,?_⟩
    rcases ha.zero_or_one p i with h | h <;> rcases hb.zero_or_one p i with g | g <;>
      rcases ha.zero_or_one r i with h' | h' <;> rcases hb.zero_or_one r i with g' | g' <;>
      first | exact ⟨h,g,h',g'⟩ | linarith
  · intro i hi
    have h₁ : A p i - B p i = -1 := (mem_filter.mp hi).2
    have hdet := hdet i (by linarith)
    have h₂ := hopp i hdet.1 hdet.2
    refine ⟨hdet.1,hdet.2,?_⟩
    rcases ha.zero_or_one p i with h | h <;> rcases hb.zero_or_one p i with g | g <;>
      rcases ha.zero_or_one r i with h' | h' <;> rcases hb.zero_or_one r i with g' | g' <;>
      first | exact ⟨h,g,h',g'⟩ | linarith
  · have hf (i : V) (hi : i ∈ P ∪ N) : i ≠ p ∧ i ≠ r := by
      rcases mem_union.mp hi with h | h
      · have hh : A p i - B p i = 1 := (mem_filter.mp h).2
        exact hdet i (by linarith)
      · have hh : A p i - B p i = -1 := (mem_filter.mp h).2
        exact hdet i (by linarith)
    intro i hi j hj
    exact hout i j (hf i hi).1 (hf i hi).2 (hf j hj).1 (hf j hj).2

end FractionalDeficit
