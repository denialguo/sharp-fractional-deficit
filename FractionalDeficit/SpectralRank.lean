import FractionalDeficit.RankRigidity

open Matrix Finset

namespace FractionalDeficit

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A B X : Matrix V V ℝ}

private theorem rank_of_entry_cover (Y : Matrix V V ℝ) (s t : Finset V)
    (hz : ∀ i j, i ∉ s → j ∉ t → Y i j = 0) : Y.rank ≤ s.card + t.card := by
  let I := {i // i ∈ s} ⊕ {j // j ∈ t}
  let L : Matrix V I ℝ := fun i k => match k with
    | .inl a => if i = a.val then 1 else 0
    | .inr b => if i ∈ s then 0 else Y i b.val
  let R : Matrix I V ℝ := fun k j => match k with
    | .inl a => Y a.val j
    | .inr b => if j = b.val then 1 else 0
  have h : L * R = Y := by
    ext i j
    simp only [Matrix.mul_apply, I, Fintype.sum_sum_type, L, R]
    rw [← sum_subtype s (fun _ => Iff.rfl) (fun a => (if i = a then 1 else 0) * Y a j),
      ← sum_subtype t (fun _ => Iff.rfl) (fun b => (if i ∈ s then 0 else Y i b) * (if j = b then 1 else 0))]
    simp only [ite_mul, mul_ite, one_mul, zero_mul, mul_one,
      mul_zero, sum_ite_eq', sum_ite_eq]
    by_cases hi : i ∈ s
    · simp [hi]
    · by_cases hj : j ∈ t
      · simp [hi,hj]
      · simp [hi,hj,hz i j hi hj]
  calc
    Y.rank = (L * R).rank := congrArg rank h.symm
    _ ≤ L.rank := rank_mul_le_left _ _
    _ ≤ s.card + t.card := by simpa [I] using L.rank_le_card_width

def spectrumBag (a : V → ℝ) : Multiset ℝ :=
  univ.val.map a

private theorem spectrumBag_count (a : V → ℝ) (x : ℝ) :
    (spectrumBag a).count x = (univ.filter (fun i => a i = x)).card := by
  classical
  rw [Multiset.count_eq_card_filter_eq, spectrumBag, Multiset.filter_map, Multiset.card_map,
    ← filter_val]
  congr 1
  ext i
  simp [eq_comm]

private theorem bag_card_eq_sum_counts (m : Multiset ℝ) (u : Finset ℝ)
    (hu : ∀ x ∈ m, x ∈ u) : m.card = ∑ x ∈ u, m.count x := by
  classical
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons x m ih =>
    have hx := hu x (Multiset.mem_cons_self _ _)
    have hm := ih (fun y hy => hu y (Multiset.mem_cons_of_mem hy))
    rw [Multiset.card_cons, hm]
    simp_rw [Multiset.count_cons]
    simp [sum_add_distrib, sum_ite_eq', hx]

private theorem rank_matching_spectra (Y : Matrix V V ℝ) (a b : V → ℝ)
    (hy : ∀ i j, a i ≠ b j → Y i j = 0) :
    Y.rank ≤ ((spectrumBag a) ∩ (spectrumBag b)).card := by
  classical
  let m := spectrumBag a
  let n := spectrumBag b
  let u := univ.image a ∪ univ.image b
  let s : Finset V := univ.filter (fun i => m.count (a i) ≤ n.count (a i))
  let t : Finset V := univ.filter (fun j => n.count (b j) < m.count (b j))
  have hY := rank_of_entry_cover Y s t (fun i j hi hj => by
    apply hy
    intro he
    have h₁ : n.count (a i) < m.count (a i) := by simpa [s] using hi
    have h₂ : m.count (b j) ≤ n.count (b j) := by simpa [t] using hj
    rw [he] at h₁
    exact (not_le_of_gt h₁) h₂)
  refine hY.trans ?_
  have hs : s.card = ∑ x ∈ u, if m.count x ≤ n.count x then m.count x else 0 := by
    rw [card_eq_sum_card_fiberwise (f := a) (t := u)
      (fun i _ => mem_union_left _ (mem_image_of_mem a (mem_univ i)))]
    apply sum_congr rfl
    intro x _
    by_cases hx : m.count x ≤ n.count x
    · rw [if_pos hx, spectrumBag_count]
      congr 1
      ext i
      simp only [s, mem_filter, mem_univ, true_and]
      exact ⟨And.right, fun hi => ⟨by simpa [hi] using hx,hi⟩⟩
    · rw [if_neg hx]
      apply card_eq_zero.mpr
      ext i
      simp only [s, mem_filter, mem_univ, true_and, not_mem_empty, iff_false]
      exact fun ⟨hh,hi⟩ => hx (by simpa [hi] using hh)
  have ht : t.card = ∑ x ∈ u, if n.count x < m.count x then n.count x else 0 := by
    rw [card_eq_sum_card_fiberwise (f := b) (t := u)
      (fun j _ => mem_union_right _ (mem_image_of_mem b (mem_univ j)))]
    apply sum_congr rfl
    intro x _
    by_cases hx : n.count x < m.count x
    · rw [if_pos hx, spectrumBag_count]
      congr 1
      ext j
      simp only [t, mem_filter, mem_univ, true_and]
      exact ⟨And.right, fun hj => ⟨by simpa [hj] using hx,hj⟩⟩
    · rw [if_neg hx]
      apply card_eq_zero.mpr
      ext j
      simp only [t, mem_filter, mem_univ, true_and, not_mem_empty, iff_false]
      exact fun ⟨hh,hj⟩ => hx (by simpa [hj] using hh)
  have hc := bag_card_eq_sum_counts (m ∩ n) u (fun x hx => by
    obtain ⟨i,hi,hxi⟩ := Multiset.mem_map.mp (Multiset.mem_inter.mp hx).1
    exact mem_union_left _ (mem_image.mpr ⟨i, mem_univ i, hxi⟩))
  rw [hs, ht, ← sum_add_distrib, hc]
  apply sum_le_sum
  intro x _
  rw [Multiset.count_inter]
  by_cases h : m.count x ≤ n.count x
  · simp [h, not_lt_of_ge h, min_eq_left h]
  · have hl := lt_of_not_ge h
    simp [h,hl,min_eq_right hl.le]

/-- The rank of an intertwiner of two real symmetric matrices is bounded by the
number of eigenvalues the matrices share, with multiplicity. -/
theorem rank_le_common_eigenvalues (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hx : A * X = X * B) :
    X.rank ≤ ((spectrumBag ha.eigenvalues) ∩ (spectrumBag hb.eigenvalues)).card := by
  let U : Matrix V V ℝ := ha.eigenvectorUnitary
  let W : Matrix V V ℝ := hb.eigenvectorUnitary
  let Y := star U * X * W
  have hA : star U * A * U = diagonal ha.eigenvalues := ha.star_mul_self_mul_eq_diagonal
  have hB : star W * B * W = diagonal hb.eigenvalues := hb.star_mul_self_mul_eq_diagonal
  have hU : U * star U = 1 := unitary.coe_mul_star_self ha.eigenvectorUnitary
  have hW : W * star W = 1 := unitary.coe_mul_star_self hb.eigenvectorUnitary
  have hd : diagonal ha.eigenvalues * Y = Y * diagonal hb.eigenvalues := by
    rw [← hA,← hB]
    simp only [Y,mul_assoc]
    rw [← mul_assoc U, hU, one_mul, ← mul_assoc W, hW, one_mul, ← mul_assoc A, hx, mul_assoc]
  have hr : Y.rank = X.rank := by
    rw [rank_mul_eq_left_of_isUnit_det _ _ (UnitaryGroup.det_isUnit hb.eigenvectorUnitary)]
    exact rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_left_inverse hU)
  rw [← hr]
  apply rank_matching_spectra
  intro i j hij
  have h := congrFun (congrFun hd i) j
  rw [diagonal_mul, mul_diagonal, mul_comm (Y i j), ← sub_eq_zero, ← sub_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hij)

private theorem bag_eq_of_two_moments (m n : Multiset ℝ)
    (hc : m.card = n.card) (hsmall : m.card ≤ 2)
    (h₁ : m.sum = n.sum)
    (h₂ : (m.map (fun x => x^2)).sum = (n.map (fun x => x^2)).sum) : m = n := by
  have hm : m.card = 0 ∨ m.card = 1 ∨ m.card = 2 := by omega
  rcases hm with hm | hm | hm
  · rw [Multiset.card_eq_zero.mp hm, Multiset.card_eq_zero.mp (hc.symm.trans hm)]
  · obtain ⟨x,rfl⟩ := Multiset.card_eq_one.mp hm
    obtain ⟨y,rfl⟩ := Multiset.card_eq_one.mp (hc.symm.trans hm)
    simpa using h₁
  obtain ⟨a,b,rfl⟩ := Multiset.card_eq_two.mp hm
  obtain ⟨c,d,rfl⟩ := Multiset.card_eq_two.mp (hc.symm.trans hm)
  simp only [Multiset.sum_pair] at h₁
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton] at h₂
  have hprod : a*b = c*d := by
    nlinarith [congrArg (fun x : ℝ => x^2) h₁]
  have hz : (a-c)*(a-d) = 0 := by
    nlinarith [congrArg (fun x : ℝ => a*x) h₁]
  rcases mul_eq_zero.mp hz with h | h
  · have ha : a = c := by linarith
    have hb : b = d := by linarith
    simp [ha,hb]
  · have ha : a = d := by linarith
    have hb : b = c := by linarith
    rw [ha,hb,Multiset.pair_comm]

private theorem common_card_add_three_le (m n : Multiset ℝ) (hn : m ≠ n)
    (hc : m.card = n.card) (h₁ : m.sum = n.sum)
    (h₂ : (m.map (fun x => x^2)).sum = (n.map (fun x => x^2)).sum) :
    (m ∩ n).card + 3 ≤ m.card := by
  classical
  have hm := Multiset.sub_add_inter m n
  have he : n - m + m ∩ n = n := by simpa [Multiset.inter_comm m n] using Multiset.sub_add_inter n m
  have cm := congrArg Multiset.card hm
  have cn := congrArg Multiset.card he
  simp only [Multiset.card_add] at cm cn
  have hc' : (m - n).card = (n - m).card := by omega
  have he' (f : ℝ → ℝ) (h : (m.map f).sum = (n.map f).sum) :
      ((m - n).map f).sum = ((n - m).map f).sum := by
    calc
      _ = (m.map f).sum - ((m ∩ n).map f).sum := by
        rw [← congrArg (fun s => (s.map f).sum) hm, Multiset.map_add, Multiset.sum_add]
        abel
      _ = (n.map f).sum - ((m ∩ n).map f).sum := by rw [h]
      _ = _ := by
        rw [← congrArg (fun s => (s.map f).sum) he, Multiset.map_add, Multiset.sum_add]
        abel
  by_contra! h
  have hs : (m - n).card ≤ 2 := by omega
  have hsmall := bag_eq_of_two_moments (m - n) (n - m) hc' hs
    (by simpa using he' id (by simpa using h₁))
    (he' (fun x => x^2) h₂)
  exact hn (hm.symm.trans ((congrArg (fun s => s + m ∩ n) hsmall).trans he))

theorem trace_pow_eigenvalues {C : Matrix V V ℝ} (hc : C.IsHermitian) (k : ℕ) :
    trace (C^k) = ∑ i, (hc.eigenvalues i)^k := by
  let U : Matrix V V ℝ := hc.eigenvectorUnitary
  let E := diagonal hc.eigenvalues
  have hu : star U * U = 1 := unitary.coe_star_mul_self hc.eigenvectorUnitary
  have hv : U * star U = 1 := unitary.coe_mul_star_self hc.eigenvectorUnitary
  have hd : C = U * E * star U := hc.spectral_theorem
  have hp (k : ℕ) : C^k = U * E^k * star U := by
    induction k with
    | zero => simp [hv]
    | succ k ih =>
      calc
        C^(k+1) = C^k * C := pow_succ _ _
        _ = (U * E^k * star U) * (U * E * star U) := congrArg₂ (· * ·) ih hd
        _ = U * E^(k+1) * star U := by
          simp only [pow_succ,mul_assoc]
          rw [← mul_assoc (star U) U, hu, one_mul]
  rw [hp, trace_mul_comm, ← mul_assoc, hu, one_mul]
  simp [E,diagonal_pow,trace_diagonal]

omit [DecidableEq V] in
private theorem momentBag (a : V → ℝ) (k : ℕ) :
    ((spectrumBag a).map (fun x => x^k)).sum = ∑ i, (a i)^k := by
  simp [spectrumBag,Multiset.map_map,Function.comp_def,Finset.sum_map_val]

omit [DecidableEq V] in
private theorem trace_eq_zero_of_adj (ha : A.IsAdjMatrix) : trace A = 0 := by
  simp [trace,Matrix.diag,ha.apply_diag]

private theorem trace_sq_of_adj (ha : A.IsAdjMatrix) :
    trace (A^2) = ∑ i, degree A i := by
  simp only [pow_two, trace, Matrix.diag, Matrix.mul_apply, degree]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [ha.symm.apply i j]
    rcases ha.zero_or_one i j with h | h <;> simp [h]

/-- For adjacency matrices with different spectra, a fractional isomorphism
has rank at most the order minus three. -/
theorem rank_le_of_distinct_spectra (ha : A.IsAdjMatrix) (hb : B.IsAdjMatrix)
    (hx : Feasible A B X)
    (hne : spectrumBag (show A.IsHermitian from by simpa [IsHermitian,
      conjTranspose_eq_transpose_of_trivial] using ha.symm).eigenvalues ≠
      spectrumBag (show B.IsHermitian from by simpa [IsHermitian,
        conjTranspose_eq_transpose_of_trivial] using hb.symm).eigenvalues) :
    X.rank + 3 ≤ Fintype.card V := by
  classical
  have hA : A.IsHermitian := by simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using ha.symm
  have hB : B.IsHermitian := by simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hb.symm
  have htr (k : ℕ) (hk : trace (A^k) = trace (B^k)) :
      ((spectrumBag hA.eigenvalues).map (fun x => x^k)).sum =
        ((spectrumBag hB.eigenvalues).map (fun x => x^k)).sum := by
    rwa [momentBag, momentBag, ← trace_pow_eigenvalues, ← trace_pow_eigenvalues]
  have ht₁ : trace (A^1) = trace (B^1) := by
    rw [pow_one,pow_one,trace_eq_zero_of_adj ha,trace_eq_zero_of_adj hb]
  obtain ⟨p,hp⟩ := exists_supported_assignment hx.1
  have ht₂ : trace (A^2) = trace (B^2) := by
    rw [trace_sq_of_adj ha,trace_sq_of_adj hb,← Equiv.sum_comp p (degree B)]
    exact sum_congr rfl fun i _ => degree_transport ha hb hx i (p i) (hp i)
  have h := common_card_add_three_le (spectrumBag hA.eigenvalues) (spectrumBag hB.eigenvalues)
    hne (by simp [spectrumBag]) (by simpa using htr 1 ht₁) (htr 2 ht₂)
  have hr := rank_le_common_eigenvalues hA hB hx.2
  exact (Nat.add_le_add_right hr 3).trans (by simpa [spectrumBag] using h)

/-- If the cube traces of an aligned equality case differ, its fractional
matrix is uniform on the support classes. -/
theorem extremizer_uniform_of_distinct_cube_traces (ha : A.IsAdjMatrix) (hb : B.IsAdjMatrix)
    (hx : Feasible A B X) (hd : ∀ i, 0 < X i i) (he : deficit X = 3)
    (ht : trace (A^3) ≠ trace (B^3)) (i j : V) :
    X i j = if j ∈ supportClass X i then ((supportClass X i).card : ℝ)⁻¹ else 0 := by
  have hr : X.rank + 3 ≤ Fintype.card V := by
    apply rank_le_of_distinct_spectra ha hb hx
    intro h
    apply ht
    rw [trace_pow_eigenvalues, trace_pow_eigenvalues, ← momentBag, ← momentBag, h]
  have hr' : (X.rank : ℝ) + 3 ≤ Fintype.card V := by exact_mod_cast hr
  have hs : (X.rank : ℝ) ≤ squareSum X := by
    unfold deficit at he
    linarith
  exact uniform_support_of_partial_isometry hx.1 hd
    (partial_isometry_of_rank_le_squareSum hx.1 hs) i j

end FractionalDeficit
