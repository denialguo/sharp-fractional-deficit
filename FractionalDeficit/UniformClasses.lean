import FractionalDeficit.SpectralRank

open Matrix Finset

namespace FractionalDeficit

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A B X : Matrix V V ℝ}

/-- Uniform averaging contributes one to the squared Frobenius norm per support class. -/
theorem squareSum_eq_card_supportClasses
    (h : ∀ i j, X i j = if j ∈ supportClass X i then ((supportClass X i).card : ℝ)⁻¹ else 0) :
    squareSum X = (supportClasses X).card := by
  classical
  have hi (i : V) : (supportClass X i).card ≠ 0 :=
    (card_pos.mpr (supportClass_nonempty _ (mem_image_of_mem _ (mem_univ i)))).ne'
  have hrow (i : V) : ∑ j, X i j^2 = ((supportClass X i).card : ℝ)⁻¹ := by
    simp_rw [h i, apply_ite (fun r : ℝ => r^2), zero_pow (by decide : 2 ≠ 0), ← sum_filter]
    rw [filter_univ_mem, sum_const, nsmul_eq_mul]
    field_simp [hi i]
    ring
  unfold squareSum
  simp_rw [hrow]
  have hm (i : V) (_ : i ∈ (univ : Finset V)) : supportClass X i ∈ supportClasses X :=
    mem_image_of_mem _ (mem_univ i)
  rw [← sum_fiberwise_of_maps_to' hm (fun c => (c.card : ℝ)⁻¹)]
  simp only [sum_const, nsmul_eq_mul]
  have hterm (c : Finset V) (hc : c ∈ supportClasses X) :
      ((univ.filter (fun i => supportClass X i = c)).card : ℝ) * (c.card : ℝ)⁻¹ = 1 := by
    rw [supportClass_fiber c hc]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (card_pos.mpr (supportClass_nonempty c hc)).ne')
  rw [sum_congr rfl hterm]
  simp

/-- The class sizes add to the number of vertices. -/
theorem sum_supportClass_sizes : (∑ c ∈ supportClasses X, c.card) = Fintype.card V := by
  have hm (i : V) (_ : i ∈ (univ : Finset V)) : supportClass X i ∈ supportClasses X :=
    mem_image_of_mem _ (mem_univ i)
  have hc := card_eq_sum_card_fiberwise hm
  rw [sum_congr rfl (fun c h => congrArg card (supportClass_fiber c h))] at hc
  simpa using hc.symm

/-- The multiset of sizes of the nonsingleton support classes. -/
noncomputable def nonsingletonSupportSizes (X : Matrix V V ℝ) : Multiset ℕ :=
  ((supportClasses X).filter (fun c => 1 < c.card)).val.map Finset.card

private theorem small_partition_of_three (s : Multiset ℕ)
    (hp : ∀ x ∈ s, 2 ≤ x) (hs : (s.map (fun x => x-1)).sum = 3) :
    s = {4} ∨ s = {3,2} ∨ s = {2,2,2} := by
  cases s using Multiset.induction_on with
  | empty => simp at hs
  | cons x s =>
    have hx := hp x (Multiset.mem_cons_self _ _)
    have hps (y : ℕ) (hy : y ∈ s) := hp y (Multiset.mem_cons_of_mem hy)
    simp only [Multiset.map_cons,Multiset.sum_cons] at hs
    cases s using Multiset.induction_on with
    | empty =>
      simp at hs
      left
      congr
    | cons y s =>
      have hy := hps y (Multiset.mem_cons_self _ _)
      have hps' (z : ℕ) (hz : z ∈ s) := hps z (Multiset.mem_cons_of_mem hz)
      simp only [Multiset.map_cons,Multiset.sum_cons] at hs
      cases s using Multiset.induction_on with
      | empty =>
        simp at hs
        right; left
        have hxy : (x = 3 ∧ y = 2) ∨ (x = 2 ∧ y = 3) := by omega
        rcases hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · rfl
        · exact Multiset.pair_comm 2 3
      | cons z s =>
        have hz := hps' z (Multiset.mem_cons_self _ _)
        have hps'' (w : ℕ) (hw : w ∈ s) := hps' w (Multiset.mem_cons_of_mem hw)
        simp only [Multiset.map_cons,Multiset.sum_cons] at hs
        cases s using Multiset.induction_on with
        | empty =>
          simp at hs
          right; right
          have he : x = 2 ∧ y = 2 ∧ z = 2 := by omega
          rcases he with ⟨rfl,rfl,rfl⟩
          rfl
        | cons w s =>
          have hw := hps'' w (Multiset.mem_cons_self _ _)
          simp only [Multiset.map_cons,Multiset.sum_cons] at hs
          omega

/-- Uniform support at deficit three permits only these nonsingleton class sizes. -/
theorem supportSizes_of_uniform_deficit_three (he : deficit X = 3)
    (h : ∀ i j, X i j = if j ∈ supportClass X i then ((supportClass X i).card : ℝ)⁻¹ else 0) :
    nonsingletonSupportSizes X = {4} ∨ nonsingletonSupportSizes X = {3,2} ∨
      nonsingletonSupportSizes X = {2,2,2} := by
  classical
  have hcard : (supportClasses X).card + 3 = Fintype.card V := by
    have hh := squareSum_eq_card_supportClasses h
    unfold deficit at he
    rw [hh] at he
    exact_mod_cast (show ((supportClasses X).card : ℝ) + 3 = Fintype.card V by linarith)
  have hp (c : Finset V) (hc : c ∈ supportClasses X) : 1 ≤ c.card :=
    card_pos.mpr (supportClass_nonempty c hc)
  have hsum : ∑ c ∈ supportClasses X, (c.card - 1) = 3 := by
    have ht := sum_tsub_distrib (s := supportClasses X) (f := Finset.card)
      (g := fun _ => 1) hp
    rw [ht,sum_supportClass_sizes]
    simp
    omega
  refine small_partition_of_three _ (fun x hx => ?_) ?_
  · obtain ⟨c,hc,rfl⟩ := Multiset.mem_map.mp hx
    have hmem : c ∈ (supportClasses X).filter (fun c => 1 < c.card) := hc
    exact (mem_filter.mp hmem).2
  · rw [nonsingletonSupportSizes,Multiset.map_map,Finset.sum_map_val, sum_filter]
    rw [← hsum]
    apply sum_congr rfl
    intro c _
    by_cases hc : 1 < c.card
    · simp [hc]
    · simp [hc,Nat.sub_eq_zero_of_le (by omega : c.card ≤ 1)]

/-- Three size-two classes, with uniform entries, give exactly the model
matrix used in the parity classification. -/
theorem threePairAverage_of_uniform_sizes
    (h : ∀ i j, X i j = if j ∈ supportClass X i then ((supportClass X i).card : ℝ)⁻¹ else 0)
    (hs : nonsingletonSupportSizes X = {2,2,2}) : ThreePairAverageForm X := by
  classical
  let C := (supportClasses X).filter (fun c => 1 < c.card)
  let S (i : V) := supportClass X i ∉ C
  have hc : C.card = 3 := by
    have he := congrArg Multiset.card hs
    simpa [nonsingletonSupportSizes,C] using he
  have htwo (c : C) : c.val.card = 2 := by
    have hm : c.val.card ∈ nonsingletonSupportSizes X :=
      Multiset.mem_map.mpr ⟨c.val,c.property,rfl⟩
    simpa [hs] using hm
  have hclass (i : V) : supportClass X i ∈ supportClasses X := mem_image_of_mem _ (mem_univ i)
  have hsingle (i : V) (hi : S i) : supportClass X i = {i} := by
    have hp := card_pos.mpr (supportClass_nonempty _ (hclass i))
    have hl : ¬ 1 < (supportClass X i).card := fun hlt => hi (mem_filter.mpr ⟨hclass i, hlt⟩)
    obtain ⟨j,hj⟩ := card_eq_one.mp (show (supportClass X i).card = 1 by omega)
    have hii := (mem_supportClass (X := X) i i).mpr (.refl _)
    rw [hj,mem_singleton] at hii
    simpa [hii] using hj
  let g : Fin 3 ≃ C := (Fintype.equivFinOfCardEq (by simpa using hc)).symm
  let b (k : Fin 3) : Bool ≃ ((g k).val : Finset V) :=
    Fintype.equivOfCardEq (by simpa using (htwo (g k)).symm)
  let f (k : Fin 3 × Bool) : V := (b k.1 k.2).val
  have hf (k : Fin 3 × Bool) : supportClass X (f k) = (g k.1).val := by
    have hm : f k ∈ (g k.1).val := (b k.1 k.2).property
    have hm' : f k ∈ univ.filter (fun i => supportClass X i = (g k.1).val) :=
      (supportClass_fiber _ (mem_filter.mp (g k.1).property).1).symm ▸ hm
    exact (mem_filter.mp hm').2
  let d (k : Fin 3 × Bool) : {i // ¬ S i} := ⟨f k, by
    intro hn
    exact hn (hf k ▸ (g k.1).property)⟩
  have hinj : Function.Injective d := by
    rintro ⟨k,u⟩ ⟨l,v⟩ he
    have hval := congrArg Subtype.val he
    have hcl := congrArg (supportClass X) hval
    change supportClass X (f (k,u)) = supportClass X (f (l,v)) at hcl
    rw [hf,hf] at hcl
    have hkl : k = l := g.injective (Subtype.ext hcl)
    subst l
    exact Prod.ext rfl ((b k).injective (Subtype.ext hval))
  have hsurj : Function.Surjective d := by
    intro i
    let c : C := ⟨supportClass X i.val, not_not.mp i.property⟩
    let k := g.symm c
    have hk : g k = c := g.apply_symm_apply c
    have hi : i.val ∈ (g k).val := by
      rw [hk]
      exact (mem_supportClass i.val i.val).mpr (.refl _)
    refine ⟨(k,(b k).symm ⟨i.val,hi⟩),Subtype.ext ?_⟩
    change ((b k) ((b k).symm ⟨i.val,hi⟩)).val = i.val
    exact congrArg Subtype.val ((b k).apply_symm_apply ⟨i.val,hi⟩)
  let p := Equiv.ofBijective d ⟨hinj,hsurj⟩
  let m := Fintype.card {i // S i}
  let a : Fin m ≃ {i // S i} := (Fintype.equivFin _).symm
  let e : PairedVertices m ≃ V := (Equiv.sumCongr a p).trans (Equiv.sumCompl S)
  have e_left (i : Fin m) : e (.inl i) = (a i).val := rfl
  have e_right (k : Fin 3 × Bool) : e (.inr k) = f k := rfl
  have hform (i j : PairedVertices m) : X (e i) (e j) = pairAverage m i j := by
    rcases i with (i|i) <;> rcases j with (j|j)
    · rw [e_left,e_left,h,hsingle _ (a i).property]
      simp [pairAverage, show (a j).val = (a i).val ↔ i = j from
        ⟨fun he => (a.injective (Subtype.ext he)).symm, fun he => he ▸ rfl⟩]
    · rw [e_left,e_right,h,hsingle _ (a i).property]
      have hne : f j ≠ (a i).val := by
        intro he
        have hm := (g j.1).property
        rw [← hf j,he] at hm
        exact (a i).property hm
      simp [pairAverage,hne]
    · rw [e_right,e_left,h,if_neg]
      · rfl
      · intro hm
        have he := (supportClass_eq_iff (f i) (a j).val).mpr ((mem_supportClass _ _).mp hm)
        exact (a j).property (he ▸ (hf i ▸ (g i.1).property))
    · rw [e_right,e_right,h,hf]
      have hm : f j ∈ (g i.1).val ↔ i.1 = j.1 := by
        rw [← hf,mem_supportClass,← supportClass_eq_iff,hf,hf]
        exact ⟨fun he => g.injective (Subtype.ext he), fun he => congrArg (fun k => (g k).val) he⟩
      simp [pairAverage,hm,htwo]
  refine ⟨m,e.symm,e.symm,fun i j => ?_⟩
  simpa using hform (e.symm i) (e.symm j)

theorem oppositeParity_of_uniform_pair_sizes (ha : A.IsAdjMatrix) (hb : B.IsAdjMatrix)
    (hn : ¬ Isomorphic A B) (hx : Feasible A B X)
    (h : ∀ i j, X i j = if j ∈ supportClass X i then ((supportClass X i).card : ℝ)⁻¹ else 0)
    (hs : nonsingletonSupportSizes X = {2,2,2}) : OppositeParityConfiguration A B X :=
  oppositeParity_of_threePairAverage ha hb hn hx (threePairAverage_of_uniform_sizes h hs)

end FractionalDeficit
