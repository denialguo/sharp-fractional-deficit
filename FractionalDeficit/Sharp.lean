import FractionalDeficit.PatternBounds

open Matrix Finset
open scoped BigOperators

namespace FractionalDeficit

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A B X : Matrix V V ℝ}

private def cut {k : ℕ} (A : Matrix V V ℝ) (f : Fin k ↪ V) : Matrix (Fin k) (Fin k) ℝ :=
  fun i j => A (f i) (f j)

omit [Fintype V] [DecidableEq V] in
private theorem cut_adj {k : ℕ} (h : IsAdjMatrix A) (f : Fin k ↪ V) :
    IsAdjMatrix (cut A f) := by
  exact ⟨fun i j => h.zero_or_one (f i) (f j), Matrix.ext fun i j => h.symm.apply (f i) (f j),
    fun i => h.apply_diag (f i)⟩

omit [DecidableEq V] in
private theorem same_off_active (ha : IsAdjMatrix A) (hb : IsAdjMatrix B)
    [DecidableRel (fun i j => A i j ≠ B i j)] {i j : V} (h : j ∉ active A B) :
    A i j = B i j := by
  by_contra hn
  exact h (mem_filter.mpr ⟨mem_univ _, i, by
    rw [ha.symm.apply i j, hb.symm.apply i j]; exact hn⟩)

omit [DecidableEq V] in
private theorem embed_active {k : ℕ} [DecidableRel (fun i j => A i j ≠ B i j)]
    (h : (active A B).card = k) :
    ∃ f : Fin k ↪ V, ∀ i, i ∈ active A B ↔ i ∈ Set.range f := by
  classical
  let e : {i // i ∈ active A B} ≃ Fin k := Fintype.equivFinOfCardEq (by simpa using h)
  let f : Fin k ↪ V := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨f, fun i => ⟨fun hi => ⟨e ⟨i,hi⟩, ?_⟩, ?_⟩⟩
  · simp [f]
  · rintro ⟨j, rfl⟩
    exact (e.symm j).property

private theorem cut_degree {k : ℕ} [DecidableRel (fun i j => A i j ≠ B i j)]
    (ha : IsAdjMatrix A) (hb : IsAdjMatrix B) (hd : ∀ i, degree A i = degree B i)
    (f : Fin k ↪ V) (hf : ∀ i, i ∈ active A B → i ∈ Set.range f) (i : Fin k) :
    degree (cut A f) i = degree (cut B f) i := by
  classical
  let S := univ.image f
  have hz : ∑ j, (A (f i) j - B (f i) j) = 0 := by
    rw [sum_sub_distrib]
    exact sub_eq_zero.mpr (hd _)
  have ho : ∑ j ∈ univ \ S, (A (f i) j - B (f i) j) = 0 := by
    apply sum_eq_zero
    intro j hj
    apply sub_eq_zero.mpr (same_off_active ha hb _)
    intro hj'
    obtain ⟨q,rfl⟩ := hf j hj'
    exact (mem_sdiff.mp hj).2 (mem_image_of_mem f (mem_univ q))
  rw [← sum_sdiff (subset_univ S), ho, zero_add] at hz
  unfold S at hz
  rw [sum_image (fun a _ b _ h => f.injective h), sum_sub_distrib] at hz
  exact sub_eq_zero.mp hz

omit [DecidableEq V] in
private theorem cut_active {k : ℕ} [DecidableRel (fun i j => A i j ≠ B i j)]
    (ha : IsAdjMatrix A) (hb : IsAdjMatrix B) (f : Fin k ↪ V)
    (hf : ∀ i, i ∈ active A B ↔ i ∈ Set.range f) (i : Fin k) :
    ∃ j, cut A f i j ≠ cut B f i j := by
  obtain ⟨j, hj⟩ := (mem_filter.mp ((hf (f i)).mpr ⟨i,rfl⟩)).2
  have hk : j ∈ active A B := by
    by_contra hn
    exact hj (same_off_active ha hb hn)
  obtain ⟨l,rfl⟩ := (hf j).mp hk
  exact ⟨l,hj⟩

private theorem lift_swap {k : ℕ} [DecidableRel (fun i j => A i j ≠ B i j)]
    (ha : IsAdjMatrix A) (hb : IsAdjMatrix B) (f : Fin k ↪ V)
    (hf : ∀ i, i ∈ active A B ↔ i ∈ Set.range f)
    (i j : Fin k) (hs : Relabels (cut A f) (cut B f) (Equiv.swap i j))
    (hw : ∀ v, v ∉ Set.range f → A (f i) v = A (f j) v) : Isomorphic A B := by
  classical
  let q := (Equiv.swap i j).viaFintypeEmbedding f
  have ho (v : V) (hv : v ∉ Set.range f) : q v = v :=
    Equiv.Perm.viaFintypeEmbedding_apply_not_mem_range _ _ hv
  have hi (u : Fin k) : q (f u) = f (Equiv.swap i j u) :=
    Equiv.Perm.viaFintypeEmbedding_apply_image _ _ _
  have hv (u : Fin k) (v : V) (hv : v ∉ Set.range f) : A (f u) v = B (q (f u)) (q v) := by
    rw [hi, ho v hv, ← same_off_active ha hb (mt (hf v).mp hv)]
    by_cases h1 : u = i
    · subst u
      simpa using hw v hv
    by_cases h2 : u = j
    · subst u
      simpa using (hw v hv).symm
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  refine ⟨q, fun u v => ?_⟩
  by_cases hu : u ∈ Set.range f
  · obtain ⟨a,rfl⟩ := hu
    by_cases hh : v ∈ Set.range f
    · obtain ⟨b,rfl⟩ := hh
      simpa only [hi] using hs a b
    · exact hv a v hh
  · by_cases hh : v ∈ Set.range f
    · obtain ⟨b,rfl⟩ := hh
      rw [ha.symm.apply (f b) u, hb.symm.apply (q (f b)) (q u)]
      exact hv b u hu
    · rw [ho u hu, ho v hh]
      exact same_off_active ha hb (mt (hf v).mp hh)

private theorem binary_ite_injective :
    Function.Injective (fun b : Bool => if b then (1 : ℝ) else 0) := by
  intro a b
  cases a <;> cases b <;> norm_num

set_option maxHeartbeats 2000000 in
private theorem four_bound [DecidableRel (fun i j => A i j ≠ B i j)]
    (ha : IsAdjMatrix A) (hb : IsAdjMatrix B) (hx : Feasible A B X) (hn : ¬ Isomorphic A B)
    (hd : ∀ i, degree A i = degree B i)
    (hopt : ∀ i j, i ≠ j → X i j + X j i ≤ X i i + X j j)
    (h4 : (active A B).card = 4) : 3 ≤ Local.offMass X univ := by
  classical
  obtain ⟨f,hf⟩ := embed_active h4
  let a : BitVec 6 := Local.graphCode 4 (cut A f)
  let b : BitVec 6 := Local.graphCode 4 (cut B f)
  have ea := Local.encode4 (cut A f) (cut_adj ha f)
  have eb := Local.encode4 (cut B f) (cut_adj hb f)
  have hbal : Local.balancedActive4 a b := by
    constructor
    · intro i
      apply Local.equal_tally
      simp only [a, b, ea, eb]
      exact cut_degree ha hb hd f (fun i => (hf i).mp) i
    · intro i
      obtain ⟨j,hj⟩ := cut_active ha hb f hf i
      exact (Local.rowDiff_iff a b i).mpr ⟨j, fun h => hj (by
        rw [← ea i j, ← eb i j, h])⟩
  obtain ⟨j, hs⟩ : ∃ j : Fin 4, Local.squareSwap a b j := by
    rcases Local.square_swap_exists a b hbal with hh | hh | hh
    · exact ⟨1,hh⟩
    · exact ⟨2,hh⟩
    · exact ⟨3,hh⟩
  have hr : Relabels (cut A f) (cut B f) (Equiv.swap 0 j) := by
    intro u v
    rw [← ea, ← eb, hs.2.2]
  obtain ⟨v, hv, hw⟩ : ∃ v, v ∉ Set.range f ∧ A (f 0) v ≠ A (f j) v := by
    by_contra! h
    exact hn (lift_swap ha hb f hf 0 j hr h)
  let F : Fin 5 ↪ V := ⟨Fin.snoc f v, by
    intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · intro _
      rfl
    · intro h
      exact (hv ⟨j, by simpa using h.symm⟩).elim
    · intro h
      exact (hv ⟨i, by simpa using h⟩).elim
    · intro h
      exact congrArg Fin.castSucc (f.injective (by simpa using h))⟩
  have hF (i : Fin 4) : F i.castSucc = f i := by
    change Fin.snoc (α := fun _ : Fin 5 => V) (fun i => f i) v i.castSucc = f i
    simp
  have hFv : F 4 = v := by
    exact Fin.snoc_last (α := fun _ : Fin 5 => V) (p := fun i : Fin 4 => f i) (x := v)
  let a5 : BitVec 10 := Local.graphCode 5 (cut A F)
  let b5 : BitVec 10 := Local.graphCode 5 (cut B F)
  have ea5 := Local.encode5 (cut A F) (cut_adj ha F)
  have eb5 := Local.encode5 (cut B F) (cut_adj hb F)
  have ht (i j : Fin 4) : Local.edge (Local.trim a5) i j = Local.edge a i j := by
    rw [Local.trim_edge]
    have hh := ea5 i.castSucc j.castSucc
    apply binary_ite_injective
    exact hh.trans ((show cut A F i.castSucc j.castSucc = cut A f i j by simp [cut,hF]).trans (ea i j).symm)
  have hu (i j : Fin 4) : Local.edge (Local.trim b5) i j = Local.edge b i j := by
    rw [Local.trim_edge]
    have hh := eb5 i.castSucc j.castSucc
    apply binary_ite_injective
    exact hh.trans ((show cut B F i.castSucc j.castSucc = cut B f i j by simp [cut,hF]).trans (eb i j).symm)
  refine Local.bound5 (X := X) ha hb hx hopt F a5 b5 ?_ ?_ ?_
  · exact fun i j => (Local.cast_decode a5 i j).trans (ea5 i j)
  · exact fun i j => (Local.cast_decode b5 i j).trans (eb5 i j)
  right
  refine ⟨?_, ?_, j, hs.1, ?_, ?_⟩
  · simpa only [Local.balancedActive4, Local.tally, Local.rowDiff, ht, hu] using hbal
  · intro i
    have hh : A (F i) (F 4) = B (F i) (F 4) := by
      rw [hFv]
      exact same_off_active ha hb (mt (hf v).mp hv)
    change cut A F i 4 = cut B F i 4 at hh
    exact binary_ite_injective ((ea5 i 4).trans (hh.trans (eb5 i 4).symm))
  · rw [ht,hu]
    exact hs.2.1
  · intro hh
    apply hw
    have hh' := congrArg (fun b : Bool => if b then (1 : ℝ) else 0) hh
    have heq := (ea5 0 4).symm.trans (hh'.trans (ea5 j.castSucc 4))
    change A (F 0) (F 4) = A (F j.castSucc) (F 4) at heq
    rwa [show F 0 = f 0 from hF 0, hF, hFv] at heq

private theorem five_bound [DecidableRel (fun i j => A i j ≠ B i j)]
    (ha : IsAdjMatrix A) (hb : IsAdjMatrix B) (hx : Feasible A B X)
    (hd : ∀ i, degree A i = degree B i)
    (hopt : ∀ i j, i ≠ j → X i j + X j i ≤ X i i + X j j)
    (h5 : (active A B).card = 5) : 3 ≤ Local.offMass X univ := by
  classical
  obtain ⟨f,hf⟩ := embed_active h5
  let a : BitVec 10 := Local.graphCode 5 (cut A f)
  let b : BitVec 10 := Local.graphCode 5 (cut B f)
  have ea := Local.encode5 (cut A f) (cut_adj ha f)
  have eb := Local.encode5 (cut B f) (cut_adj hb f)
  refine Local.bound5 (X := X) ha hb hx hopt f a b ?_ ?_ ?_
  · exact fun i j => (Local.cast_decode a i j).trans (ea i j)
  · exact fun i j => (Local.cast_decode b i j).trans (eb i j)
  left
  constructor
  · intro i
    apply Local.equal_tally
    simp only [a,b,ea,eb]
    exact cut_degree ha hb hd f (fun i => (hf i).mp) i
  · intro i
    obtain ⟨j,hj⟩ := cut_active ha hb f hf i
    exact (Local.rowDiff_iff a b i).mpr ⟨j,fun hh => hj (by rw [← ea, ← eb, hh])⟩

set_option maxHeartbeats 5000000 in
private theorem centers_bound [DecidableRel (fun i j => A i j ≠ B i j)]
    (ha : IsAdjMatrix A) (hb : IsAdjMatrix B) (hx : Feasible A B X)
    (hd : ∀ i, degree A i = degree B i)
    (hopt : ∀ i j, i ≠ j → X i j + X j i ≤ X i i + X j j)
    (hcard : 5 < (active A B).card) (w : V → ℕ)
    (hw : ∀ i, w i ≤ 2) (hc : ∀ i j, A i j ≠ B i j → 2 ≤ w i + w j)
    (hsum : ∑ i, w i ≤ 5) : 3 ≤ Local.offMass X univ := by
  classical
  obtain ⟨p,r,hpr,hce,P,N,hP,hN,hPN,hp,hn,hleaf⟩ := exists_centers ha hb hd hcard w hw hc hsum
  obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp (show 1 < P.card by omega)
  obtain ⟨x,hx',y,hy,hxy⟩ := one_lt_card.mp (show 1 < N.card by omega)
  obtain ⟨hup,hur,hpu,hbu,hru,hbru⟩ := hp u hu
  obtain ⟨hvp,hvr,hpv,hbv,hrv,hbrv⟩ := hp v hv
  obtain ⟨hxp,hxr,hpx,hbx,hrx,hbrx⟩ := hn x hx'
  obtain ⟨hyp,hyr,hpy,hby,hry,hbry⟩ := hn y hy
  have hne {i j : V} (hi : i ∈ P) (hj : j ∈ N) : i ≠ j := by
    rintro rfl
    exact disjoint_left.mp hPN hi hj
  have hux := hne hu hx'
  have huy := hne hu hy
  have hvx := hne hv hx'
  have hvy := hne hv hy
  let f : Fin 6 ↪ V := ⟨![p,r,u,v,x,y], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
    | rfl
    | exfalso
      first
      | exact hpr hij
      | exact hpr hij.symm
      | exact hup hij
      | exact hup hij.symm
      | exact hur hij
      | exact hur hij.symm
      | exact hvp hij
      | exact hvp hij.symm
      | exact hvr hij
      | exact hvr hij.symm
      | exact hxp hij
      | exact hxp hij.symm
      | exact hxr hij
      | exact hxr hij.symm
      | exact hyp hij
      | exact hyp hij.symm
      | exact hyr hij
      | exact hyr hij.symm
      | exact huv hij
      | exact huv hij.symm
      | exact hux hij
      | exact hux hij.symm
      | exact huy hij
      | exact huy hij.symm
      | exact hvx hij
      | exact hvx hij.symm
      | exact hvy hij
      | exact hvy hij.symm
      | exact hxy hij
      | exact hxy hij.symm⟩
  let a : BitVec 15 := Local.graphCode 6 (cut A f)
  let b : BitVec 15 := Local.graphCode 6 (cut B f)
  have ea := Local.encode6 (cut A f) (cut_adj ha f)
  have eb := Local.encode6 (cut B f) (cut_adj hb f)
  refine Local.bound6 (X := X) ha hb hx hopt f a b ?_ ?_ ?_
  · exact fun i j => (Local.cast_decode a i j).trans (ea i j)
  · exact fun i j => (Local.cast_decode b i j).trans (eb i j)
  have same (i j : Fin 6) (h : cut A f i j = cut B f i j) :
      Local.edge a i j = Local.edge b i j :=
    binary_ite_injective ((ea i j).trans (h.trans (eb i j).symm))
  have differ (i j : Fin 6) (bit : Bool)
      (h₁ : cut A f i j = if bit then 1 else 0)
      (h₂ : cut B f i j = if !bit then 1 else 0) :
      Local.edge a i j = bit ∧ Local.edge b i j = !bit :=
    ⟨binary_ite_injective ((ea i j).trans h₁), binary_ite_injective ((eb i j).trans h₂)⟩
  have h₁ := hleaf u (mem_union_left _ hu) v (mem_union_left _ hv)
  have h₂ := hleaf u (mem_union_left _ hu) x (mem_union_right _ hx')
  have h₃ := hleaf u (mem_union_left _ hu) y (mem_union_right _ hy)
  have h₄ := hleaf v (mem_union_left _ hv) x (mem_union_right _ hx')
  have h₅ := hleaf v (mem_union_left _ hv) y (mem_union_right _ hy)
  have h₆ := hleaf x (mem_union_right _ hx') y (mem_union_right _ hy)
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first
    | exact False.elim (not_lt_of_ge (by decide) hij)
    | exact same _ _ (by assumption)
    | exact differ _ _ true (by assumption) (by assumption)
    | exact differ _ _ false (by assumption) (by assumption)

theorem assignment_weight_bound (ha : IsAdjMatrix A) (hb : IsAdjMatrix B)
    (hn : ¬ Isomorphic A B) (hx : Feasible A B X) (q : Equiv.Perm V) :
    3 ≤ (Fintype.card V : ℝ) - assignmentWeight X q := by
  classical
  obtain ⟨p, hp, hpmax⟩ := exists_optimal_degree_assignment ha hb hx
  let B' := align p B
  let X' := alignCols p X
  have hb' : IsAdjMatrix B' := align_adjacency hb p
  have hx' : Feasible A B' X' := align_feasible hx p
  have hd' (i : V) : degree A i = degree B' i := (hp i).trans (align_degree p i).symm
  have hn' : ¬ Isomorphic A B' := by
    rintro ⟨r,hr⟩
    exact hn ⟨r.trans p,hr⟩
  have hne : A ≠ B' := fun h => hn' ⟨Equiv.refl V, fun i j => congrFun (congrFun h i) j⟩
  have hopt := align_transposition p hpmax
  have hT : Local.offMass X' univ = (Fintype.card V : ℝ) - assignmentWeight X p := by
    simp [Local.offMass, sum_sub_distrib, alignCols, X', assignmentWeight]
  have hbnd : 3 ≤ Local.offMass X' univ := by
    by_contra! ht
    have h4 := active_card_ge_four ha hb' hd' hne
    by_cases hh4 : (active A B').card = 4
    · exact (not_le.mpr ht) (four_bound ha hb' hx' hn' hd' hopt hh4)
    by_cases hh5 : (active A B').card = 5
    · exact (not_le.mpr ht) (five_bound ha hb' hx' hd' hopt hh5)
    obtain ⟨w,hw,hc,hs⟩ := exists_small_half_cover (fun i j => A i j ≠ B' i j)
      (fun i => 1 - X' i i) (fun i => sub_nonneg.mpr (le_one_of_mem_doublyStochastic hx'.1))
      (fun i => sub_le_self _ (nonneg_of_mem_doublyStochastic hx'.1))
      (fun _ _ h => disagreement_cover ha hb' hx' h) ht
    exact (not_le.mpr ht) (centers_bound ha hb' hx' hd' hopt (by omega) w hw hc hs)
  linarith [hpmax q]

theorem deficit_bound (ha : IsAdjMatrix A) (hb : IsAdjMatrix B)
    (hn : ¬ Isomorphic A B) (hx : Feasible A B X) : 3 ≤ deficit X := by
  have h := squareSum_le_assignment_of_bound X hx.1 ((Fintype.card V : ℝ) - 3)
    (fun p => by linarith [assignment_weight_bound ha hb hn hx p])
  unfold deficit
  linarith

theorem simpleGraph_deficit_bound (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hn : ¬ Nonempty (G ≃g H))
    (hx : Feasible (G.adjMatrix ℝ) (H.adjMatrix ℝ) X) : 3 ≤ deficit X :=
  deficit_bound (G.isAdjMatrix_adjMatrix ℝ) (H.isAdjMatrix_adjMatrix ℝ)
    (fun h => hn (graphIso_iff.mp h)) hx

end FractionalDeficit
