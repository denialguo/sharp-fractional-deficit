import FractionalDeficit.Basic

open Matrix Finset
open scoped BigOperators

namespace FractionalDeficit

abbrev PairedVertices (m : ℕ) := Fin m ⊕ (Fin 3 × Bool)

/-- Three uniform two-vertex averaging blocks and identity on the other vertices. -/
noncomputable def pairAverage (m : ℕ) : Matrix (PairedVertices m) (PairedVertices m) ℝ
  | .inl i, .inl j => if i = j then 1 else 0
  | .inr i, .inr j => if i.1 = j.1 then 1/2 else 0
  | _, _ => 0

/-- The orientation of the matching between two distinct pairs. -/
def matchingOrientation (s : Bool × Bool × Bool) (i j : Fin 3) : Bool :=
  if min i j = 0 then (if max i j = 1 then s.1 else s.2.2) else s.2.1

/-- Flipping the orientation of an odd number of the three matchings changes parity. -/
def matchingParity (s : Bool × Bool × Bool) : Bool :=
  (s.1 ^^ s.2.1) ^^ s.2.2

def pairedAdjacency {m : ℕ} (rest : Fin m → Fin m → Bool)
    (attach : Fin m → Fin 3 → Bool) (internal : Fin 3 → Bool)
    (s : Bool × Bool × Bool) : PairedVertices m → PairedVertices m → Bool
  | .inl i, .inl j => rest i j
  | .inl i, .inr j => attach i j.1
  | .inr i, .inl j => attach j i.1
  | .inr i, .inr j =>
    if i.1 = j.1 then (i.2 != j.2) && internal i.1
    else (i.2 ^^ matchingOrientation s i.1 j.1) == j.2

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The candidate equality classification with independent labelings of both graphs. -/
def OppositeParityConfiguration (A B X : Matrix V V ℝ) : Prop :=
  ∃ (m : ℕ) (a b : V ≃ PairedVertices m)
    (rest : Fin m → Fin m → Bool) (attach : Fin m → Fin 3 → Bool)
    (internal : Fin 3 → Bool) (s t : Bool × Bool × Bool),
    matchingParity s ≠ matchingParity t ∧
    (∀ i j, A i j = if pairedAdjacency rest attach internal s (a i) (a j) then 1 else 0) ∧
    (∀ i j, B i j = if pairedAdjacency rest attach internal t (b i) (b j) then 1 else 0) ∧
    ∀ i j, X i j = pairAverage m (a i) (b j)

theorem pairAverage_deficit (m : ℕ) : deficit (pairAverage m) = 3 := by
  have ha (i : Fin m) :
      (∑ j, pairAverage m (Sum.inl i) j ^ 2) = 1 := by
    classical
    simp [Fintype.sum_sum_type, pairAverage, apply_ite (fun r : ℝ => r ^ 2)]
  have hb (i : Fin 3 × Bool) :
      (∑ j, pairAverage m (Sum.inr i) j ^ 2) = 1/2 := by
    classical
    norm_num [Fintype.sum_sum_type, Fintype.sum_prod_type, pairAverage,
      apply_ite (fun r : ℝ => r ^ 2), sum_ite_eq]
  unfold deficit squareSum
  rw [Fintype.sum_sum_type]
  simp_rw [ha, hb]
  simp [PairedVertices, sum_const, nsmul_eq_mul]
  ring

omit [DecidableEq V] in
theorem oppositeParity_deficit {A B X : Matrix V V ℝ}
    (h : OppositeParityConfiguration A B X) : deficit X = 3 := by
  obtain ⟨m,a,b,_,_,_,_,_,_,_,_,hX⟩ := h
  have hs : squareSum X = squareSum (pairAverage m) := by
    unfold squareSum
    simp_rw [hX]
    calc
      _ = ∑ i, ∑ j, pairAverage m (a i) j ^ 2 :=
        sum_congr rfl fun i _ => Equiv.sum_comp b (fun j => pairAverage m (a i) j ^ 2)
      _ = _ := Equiv.sum_comp a (fun i => ∑ j, pairAverage m i j ^ 2)
  unfold deficit
  rw [hs, Fintype.card_congr a]
  exact pairAverage_deficit m

private def score (X Y : Matrix V V ℝ) : ℝ := ∑ i, ∑ j, X i j * Y i j

private theorem score_perm (X : Matrix V V ℝ) (p : Equiv.Perm V) :
    score X (p.permMatrix ℝ) = assignmentWeight X p := by
  simp [score, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, assignmentWeight]

omit [DecidableEq V] in
private theorem score_linear (X : Matrix V V ℝ) : IsLinearMap ℝ (score X) := by
  constructor
  · intro Y Z
    simp [score, mul_add, sum_add_distrib]
  · intro s Y
    simp [score, Finset.mul_sum, mul_left_comm]

/-- Equality in the assignment averaging bound forces every permutation in
the positive support to have the same maximal weight. -/
theorem supported_assignment_at_saturation (X : Matrix V V ℝ)
    (hx : X ∈ doublyStochastic ℝ V) (p : Equiv.Perm V)
    (hp : ∀ i, 0 < X i (p i))
    (hmax : ∀ q, assignmentWeight X q ≤ squareSum X) :
    assignmentWeight X p = squareSum X := by
  classical
  rcases isEmpty_or_nonempty V with _ | hV
  · simp [assignmentWeight, squareSum]
  have he : ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∀ i, a ≤ X i (p i) := by
    obtain ⟨i,_,hi⟩ := exists_min_image univ (fun i => X i (p i))
      ⟨hV.some,mem_univ _⟩
    exact ⟨X i (p i), hp i, le_one_of_mem_doublyStochastic hx, fun j => hi j (mem_univ _)⟩
  obtain ⟨a,ha,ha1,haX⟩ := he
  let P := p.permMatrix ℝ
  have hpos : ∀ i j, 0 ≤ (X - a • P) i j := by
    intro i j
    change 0 ≤ X i j - a * P i j
    have hP : P i j = if p i = j then 1 else 0 := by
      simp [P, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
    by_cases h : p i = j
    · rw [← h]
      simpa [hP, P, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply] using sub_nonneg.mpr (haX i)
    · simpa [hP, h] using (nonneg_of_mem_doublyStochastic hx : 0 ≤ X i j)
  have hPds : P ∈ doublyStochastic ℝ V := permMatrix_mem_doublyStochastic
  have hr (i : V) : ∑ j, (X - a • P) i j = 1-a := by
    simp [Matrix.sub_apply, Matrix.smul_apply, sum_sub_distrib, ← mul_sum,
      sum_row_of_mem_doublyStochastic hx, sum_row_of_mem_doublyStochastic hPds]
  have hc (j : V) : ∑ i, (X - a • P) i j = 1-a := by
    simp [Matrix.sub_apply, Matrix.smul_apply, sum_sub_distrib, ← mul_sum,
      sum_col_of_mem_doublyStochastic hx, sum_col_of_mem_doublyStochastic hPds]
  obtain ⟨Y,hy,hY⟩ := (exists_mem_doublyStochastic_eq_smul_iff
    (M := X - a • P) (sub_nonneg.mpr ha1)).mpr ⟨hpos,hr,hc⟩
  have hXY : X = a • P + (1-a) • Y := by
    rw [← hY, add_sub_cancel]
  have hyS : score X Y ≤ squareSum X := by
    have hconv : Y ∈ convexHull ℝ {q.permMatrix ℝ | q : Equiv.Perm V} := by
      rw [← doublyStochastic_eq_convexHull_permMatrix (R := ℝ) (n := V)]
      exact hy
    have hsub : {q.permMatrix ℝ | q : Equiv.Perm V} ⊆ {Y | score X Y ≤ squareSum X} := by
      rintro _ ⟨q,rfl⟩
      change score X (q.permMatrix ℝ) ≤ squareSum X
      rw [score_perm]
      exact hmax q
    exact convexHull_min hsub (convex_halfSpace_le (score_linear X) _) hconv
  have hX : score X X = squareSum X := by simp [score, squareSum, pow_two]
  have hlin := score_linear X
  have heval := (congrArg (score X) hXY).symm.trans hX
  change score X (a • p.permMatrix ℝ + (1-a) • Y) = _ at heval
  rw [hlin.map_add, hlin.map_smul, hlin.map_smul, score_perm] at heval
  simp only [smul_eq_mul] at heval
  have hle := mul_le_mul_of_nonneg_left hyS (sub_nonneg.mpr ha1)
  have he' : a * squareSum X ≤ a * assignmentWeight X p := by nlinarith
  exact le_antisymm (hmax p) (le_of_mul_le_mul_left he' ha)

private def parityMatrix {m : ℕ} (rest : Fin m → Fin m → Bool)
    (attach : Fin m → Fin 3 → Bool) (internal : Fin 3 → Bool)
    (s : Bool × Bool × Bool) : Matrix (PairedVertices m) (PairedVertices m) ℝ :=
  fun i j => if pairedAdjacency rest attach internal s i j then 1 else 0

private theorem pairAverage_ds (m : ℕ) :
    pairAverage m ∈ doublyStochastic ℝ (PairedVertices m) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨?_,?_,?_⟩
  · rintro (i | ⟨i,b⟩) (j | ⟨j,c⟩) <;> simp [pairAverage]
    all_goals split <;> norm_num
  · rintro (i | ⟨i,b⟩) <;>
      norm_num [Fintype.sum_sum_type, Fintype.sum_prod_type, pairAverage, sum_ite_eq, sum_ite_eq']
  · rintro (j | ⟨j,c⟩) <;>
      norm_num [Fintype.sum_sum_type, Fintype.sum_prod_type, pairAverage, sum_ite_eq, sum_ite_eq']

private theorem rightAverage_single {m : ℕ}
    (C : Matrix (PairedVertices m) (PairedVertices m) ℝ) (i : PairedVertices m) (j : Fin m) :
    (C * pairAverage m) i (.inl j) = C i (.inl j) := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type, pairAverage, mul_ite, sum_ite_eq']

private theorem leftAverage_single {m : ℕ}
    (C : Matrix (PairedVertices m) (PairedVertices m) ℝ) (i : Fin m) (j : PairedVertices m) :
    (pairAverage m * C) (.inl i) j = C (.inl i) j := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type, pairAverage, ite_mul, sum_ite_eq]

private theorem rightAverage_pair {m : ℕ}
    (C : Matrix (PairedVertices m) (PairedVertices m) ℝ) (i : PairedVertices m) (j : Fin 3 × Bool) :
    (C * pairAverage m) i (.inr j) = ∑ b : Bool, C i (.inr (j.1,b)) * (1/2) := by
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, pairAverage,
    mul_zero, sum_const_zero, zero_add]
  rw [sum_comm]
  simp [mul_ite, sum_ite_eq']

private theorem leftAverage_pair {m : ℕ}
    (C : Matrix (PairedVertices m) (PairedVertices m) ℝ) (i : Fin 3 × Bool) (j : PairedVertices m) :
    (pairAverage m * C) (.inr i) j = ∑ b : Bool, (1/2) * C (.inr (i.1,b)) j := by
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, pairAverage,
    zero_mul, sum_const_zero, zero_add]
  rw [sum_comm]
  simp [ite_mul, sum_ite_eq]

private theorem coded_intertwiner {m : ℕ} (rest : Fin m → Fin m → Bool)
    (attach : Fin m → Fin 3 → Bool) (inside : Fin 3 → Bool)
    (s t : Bool × Bool × Bool) :
    parityMatrix rest attach inside s * pairAverage m =
      pairAverage m * parityMatrix rest attach inside t := by
  ext i j
  rcases i with (i | ⟨i,b⟩) <;> rcases j with (j | ⟨j,c⟩)
  · simp [rightAverage_single, leftAverage_single, parityMatrix, pairedAdjacency]
  · simp [rightAverage_pair, leftAverage_single, parityMatrix, pairedAdjacency]
  · simp [rightAverage_single, leftAverage_pair, parityMatrix, pairedAdjacency]
  · simp only [rightAverage_pair, leftAverage_pair, parityMatrix, pairedAdjacency]
    by_cases h : i = j
    · subst j
      cases b <;> cases c <;> cases inside i <;> norm_num
    · cases b <;> cases c <;> cases matchingOrientation s i j <;>
        cases matchingOrientation t i j <;> norm_num [h]

theorem oppositeParity_feasible {A B X : Matrix V V ℝ} (h : OppositeParityConfiguration A B X) :
    Feasible A B X := by
  obtain ⟨m,a,b,rest,attach,inside,s,t,_,hA,hB,hX⟩ := h
  have hds := pairAverage_ds m
  constructor
  · rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j => hX i j ▸ ?_, ?_, ?_⟩
    · exact nonneg_of_mem_doublyStochastic hds
    · intro i
      simp_rw [hX]
      exact (Equiv.sum_comp b (pairAverage m (a i))).trans (sum_row_of_mem_doublyStochastic hds _)
    · intro j
      simp_rw [hX]
      exact (Equiv.sum_comp a (fun i => pairAverage m i (b j))).trans
        (sum_col_of_mem_doublyStochastic hds _)
  · ext i j
    have he := congrFun (congrFun (coded_intertwiner rest attach inside s t) (a i)) (b j)
    simp only [Matrix.mul_apply] at he ⊢
    simp_rw [hA,hB,hX]
    rw [show (∑ k, (if pairedAdjacency rest attach inside s (a i) (a k) = true then 1 else 0) *
          pairAverage m (a k) (b j)) = ∑ k, parityMatrix rest attach inside s (a i) k *
          pairAverage m k (b j) from Equiv.sum_comp a (fun k => parityMatrix rest attach inside s (a i) k * pairAverage m k (b j)),
        show (∑ k, pairAverage m (a i) (b k) *
          (if pairedAdjacency rest attach inside t (b k) (b j) = true then 1 else 0)) =
          ∑ k, pairAverage m (a i) k * parityMatrix rest attach inside t k (b j)
          from Equiv.sum_comp b (fun k => pairAverage m (a i) k * parityMatrix rest attach inside t k (b j))]
    exact he


private abbrev Link := Bool × Bool
private abbrev Links := Link × Link × Link

private def linkAt (s : Links) (i j : Fin 3) : Link :=
  if min i j = 0 then (if max i j = 1 then s.1 else s.2.2) else s.2.1

private theorem linkAt_symm (s : Links) (i j : Fin 3) : linkAt s j i = linkAt s i j := by
  simp [linkAt, min_comm, max_comm]

private def linkWeight (l : Link) : ℕ := l.1.toNat + l.2.toNat
private def linkValue (l : Link) (b c : Bool) : Bool := if b = c then l.1 else l.2

private def signs (s : Links) : Bool × Bool × Bool :=
  (s.1.2,s.2.1.2,s.2.2.2)

private abbrev CanFlip (s t : Links) :=
  ∃ f : Fin 3 → Bool, ∀ i j : Fin 3, i < j → ∀ b c : Bool,
    linkValue (linkAt s i j) b c = linkValue (linkAt t i j) (b ^^ f i) (c ^^ f j)

private abbrev OddDifference (s t : Links) :=
  (∀ i j : Fin 3, i < j → linkWeight (linkAt s i j) = 1 ∧ linkWeight (linkAt t i j) = 1) ∧
  matchingParity (signs s) ≠ matchingParity (signs t)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem finite_links : ∀ s t : Links,
    (∀ i j : Fin 3, i < j → linkWeight (linkAt s i j) = linkWeight (linkAt t i j)) →
    CanFlip s t ∨ OddDifference s t := by
  decide

private def asReal (b : Bool) : ℝ := if b then 1 else 0

private theorem asReal_inj : Function.Injective asReal := by
  intro x y
  cases x <;> cases y <;> norm_num [asReal]

private noncomputable def asBit (x : ℝ) : Bool := decide (x = 1)

private theorem asReal_asBit {x : ℝ} (h : x = 0 ∨ x = 1) : asReal (asBit x) = x := by
  rcases h with h | h <;> norm_num [h, asBit, asReal]

private theorem asReal_nonneg (b : Bool) : 0 ≤ asReal b := by cases b <;> norm_num [asReal]

private theorem pairAverage_symm (m : ℕ) : (pairAverage m).IsSymm := by
  ext i j
  rcases i with (i | i) <;> rcases j with (j | j) <;> simp [pairAverage, eq_comm]

private theorem pairAverage_reverse {m : ℕ} {A B : Matrix (PairedVertices m) (PairedVertices m) ℝ}
    (ha : A.IsSymm) (hb : B.IsSymm) (h : A * pairAverage m = pairAverage m * B) :
    B * pairAverage m = pairAverage m * A := by
  have hh := congrArg Matrix.transpose h
  rw [transpose_mul, transpose_mul, ha, hb, pairAverage_symm] at hh
  exact hh.symm

private theorem pair_row_col {m : ℕ} {A B : Matrix (PairedVertices m) (PairedVertices m) ℝ}
    (h : A * pairAverage m = pairAverage m * B) (i j : Fin 3) (b c : Bool) :
    A (.inr (i,b)) (.inr (j,false)) + A (.inr (i,b)) (.inr (j,true)) =
      B (.inr (i,false)) (.inr (j,c)) + B (.inr (i,true)) (.inr (j,c)) := by
  have he := congrFun (congrFun h (.inr (i,b))) (.inr (j,c))
  rw [rightAverage_pair, leftAverage_pair] at he
  simp at he
  linarith

private theorem pair_block {m : ℕ} {A B : Matrix (PairedVertices m) (PairedVertices m) ℝ}
    (ha : A.IsSymm) (hb : B.IsSymm) (h : A * pairAverage m = pairAverage m * B)
    (i j : Fin 3) (b c : Bool) :
    A (.inr (i,b)) (.inr (j,c)) =
      if b = c then A (.inr (i,false)) (.inr (j,false)) else A (.inr (i,false)) (.inr (j,true)) := by
  have h0 := pair_row_col h i j false false
  have h1 := pair_row_col h i j true false
  have hr := pairAverage_reverse ha hb h
  have h2 := pair_row_col hr i j false false
  have h3 := pair_row_col hr i j false true
  cases b <;> cases c <;> simp <;> linarith

private theorem pair_degree {m : ℕ} {A B : Matrix (PairedVertices m) (PairedVertices m) ℝ}
    (ha : A.IsSymm) (hb : B.IsSymm) (h : A * pairAverage m = pairAverage m * B) (i j : Fin 3) :
    A (.inr (i,false)) (.inr (j,false)) + A (.inr (i,false)) (.inr (j,true)) =
      B (.inr (i,false)) (.inr (j,false)) + B (.inr (i,false)) (.inr (j,true)) := by
  have h0 := pair_row_col h i j false false
  have hh := pair_block hb ha (pairAverage_reverse ha hb h) i j true false
  simp at hh
  linarith

private noncomputable def linksOf {m : ℕ} (A : Matrix (PairedVertices m) (PairedVertices m) ℝ) : Links :=
  let l (i j : Fin 3) := (asBit (A (.inr (i,false)) (.inr (j,false))),
                       asBit (A (.inr (i,false)) (.inr (j,true))))
  (l 0 1,l 1 2,l 0 2)

private theorem links_correct {m : ℕ} {A B : Matrix (PairedVertices m) (PairedVertices m) ℝ}
    (ha : A.IsAdjMatrix) (hb : B.IsSymm) (h : A * pairAverage m = pairAverage m * B)
    (i j : Fin 3) (hij : i < j) (b c : Bool) :
    A (.inr (i,b)) (.inr (j,c)) = asReal (linkValue (linkAt (linksOf A) i j) b c) := by
  rw [pair_block ha.symm hb h i j b c]
  have h0 := asReal_asBit (ha.zero_or_one (.inr (i,false)) (.inr (j,false)))
  have h1 := asReal_asBit (ha.zero_or_one (.inr (i,false)) (.inr (j,true)))
  fin_cases i <;> fin_cases j <;> try exact False.elim ((not_lt_of_ge (by decide)) hij)
  all_goals by_cases he : b = c
  all_goals
    simp only [linkValue, he, if_true, if_false]
    first | exact h0.symm | exact h1.symm

private def flipPairs {m : ℕ} (f : Fin 3 → Bool) : Equiv.Perm (PairedVertices m) :=
  Equiv.sumCongr (Equiv.refl _) {
    toFun := fun x => (x.1,x.2 ^^ f x.1)
    invFun := fun x => (x.1,x.2 ^^ f x.1)
    left_inv := fun x => by rcases x with ⟨i,b⟩; simp [Bool.xor_assoc]
    right_inv := fun x => by rcases x with ⟨i,b⟩; simp [Bool.xor_assoc] }

private theorem linkWeight_real (l : Link) :
    (linkWeight l : ℝ) = asReal l.1 + asReal l.2 := by
  rcases l with ⟨a,b⟩
  cases a <;> cases b <;> norm_num [linkWeight,asReal]

private theorem link_match (l : Link) (h : linkWeight l = 1) (b c : Bool) :
    linkValue l b c = ((b ^^ l.2) == c) := by
  rcases l with ⟨a,d⟩
  cases a <;> cases d <;> cases b <;> cases c <;> simp [linkWeight,linkValue] at h ⊢

private theorem sign_linkAt (s : Links) (i j : Fin 3) :
    matchingOrientation (signs s) i j = (linkAt s i j).2 := by
  simp [matchingOrientation, signs, linkAt]
  split <;> (try split) <;> rfl

private theorem left_attached {m : ℕ}
    {A B : Matrix (PairedVertices m) (PairedVertices m) ℝ}
    (h : A * pairAverage m = pairAverage m * B) (r : Fin m) (i : Fin 3) (b c : Bool) :
    B (.inl r) (.inr (i,b)) = B (.inl r) (.inr (i,c)) := by
  have he (b : Bool) := congrFun (congrFun h (.inl r)) (.inr (i,b))
  simp only [rightAverage_pair,leftAverage_single] at he
  exact (he b).symm.trans (he c)

/-- Once the fractional map has the three averaging blocks, parity is the
only obstruction to isomorphism. -/
theorem oppositeParity_of_pairAverage {m : ℕ}
    {A B : Matrix (PairedVertices m) (PairedVertices m) ℝ}
    (ha : A.IsAdjMatrix) (hb : B.IsAdjMatrix) (hn : ¬ Isomorphic A B)
    (h : Feasible A B (pairAverage m)) :
    OppositeParityConfiguration A B (pairAverage m) := by
  have hr := pairAverage_reverse ha.symm hb.symm h.2
  let s := linksOf A
  let t := linksOf B
  have hs (i j : Fin 3) (hij : i < j) (b c : Bool) :=
    links_correct ha hb.symm h.2 i j hij b c
  have ht (i j : Fin 3) (hij : i < j) (b c : Bool) :=
    links_correct hb ha.symm hr i j hij b c
  have hdegrees (i j : Fin 3) (hij : i < j) : linkWeight (linkAt s i j) = linkWeight (linkAt t i j) := by
    have he := pair_degree ha.symm hb.symm h.2 i j
    rw [hs i j hij false false, hs i j hij false true, ht i j hij false false, ht i j hij false true] at he
    simp [linkValue] at he
    change asReal ((linkAt s i j).1) + asReal ((linkAt s i j).2) = _ at he
    rw [← linkWeight_real, ← linkWeight_real] at he
    exact_mod_cast he
  let rest (r q : Fin m) := asBit (A (.inl r) (.inl q))
  let attach (r : Fin m) (i : Fin 3) := asBit (A (.inl r) (.inr (i,false)))
  let inner (i : Fin 3) := asBit (A (.inr (i,false)) (.inr (i,true)))
  have hrest (r q : Fin m) : A (.inl r) (.inl q) = B (.inl r) (.inl q) := by
    simpa only [rightAverage_single,leftAverage_single] using
      congrFun (congrFun h.2 (.inl r)) (.inl q)
  have har (r : Fin m) (i : Fin 3) (b : Bool) : A (.inl r) (.inr (i,b)) = asReal (attach r i) :=
    (left_attached hr r i b false).trans (asReal_asBit (ha.zero_or_one _ _)).symm
  have hbr (r : Fin m) (i : Fin 3) (b : Bool) : B (.inl r) (.inr (i,b)) = asReal (attach r i) := by
    have he := congrFun (congrFun h.2 (.inl r)) (.inr (i,b))
    rw [rightAverage_pair,leftAverage_single] at he
    simp [har] at he
    linarith
  have hi (i : Fin 3) : A (.inr (i,false)) (.inr (i,true)) = B (.inr (i,false)) (.inr (i,true)) := by
    simpa only [ha.apply_diag,hb.apply_diag,zero_add] using pair_degree ha.symm hb.symm h.2 i i
  have hai (i : Fin 3) (b c : Bool) :
      A (.inr (i,b)) (.inr (i,c)) = asReal ((b != c) && inner i) := by
    have hh := (asReal_asBit (ha.zero_or_one (.inr (i,false)) (.inr (i,true)))).symm
    cases b <;> cases c
    · exact ha.apply_diag _
    · exact hh
    · rw [ha.symm.apply (.inr (i,false)) (.inr (i,true))]
      exact hh
    · exact ha.apply_diag _
  have hbi (i : Fin 3) (b c : Bool) :
      B (.inr (i,b)) (.inr (i,c)) = asReal ((b != c) && inner i) := by
    have hh := (hi i).symm.trans (hai i false true)
    cases b <;> cases c
    · exact hb.apply_diag _
    · exact hh
    · rw [hb.symm.apply (.inr (i,false)) (.inr (i,true))]
      exact hh
    · exact hb.apply_diag _
  obtain ⟨hlinks, hsigns⟩ := (finite_links s t hdegrees).resolve_left (fun ⟨f,hf⟩ => by
    apply hn
    refine ⟨flipPairs f,?_⟩
    rintro (r | ⟨i,b⟩) (q | ⟨j,c⟩)
    · exact hrest r q
    · exact (har r j c).trans (hbr r j _).symm
    · change A (.inr (i,b)) (.inl q) = B (.inr (i,b ^^ f i)) (.inl q)
      rw [ha.symm.apply (Sum.inl q), hb.symm.apply (Sum.inl q), har, hbr]
    · change A (.inr (i,b)) (.inr (j,c)) = B (.inr (i,b ^^ f i)) (.inr (j,c ^^ f j))
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact (hs i j hlt b c).trans ((congrArg asReal (hf i j hlt b c)).trans (ht i j hlt _ _).symm)
      · rw [hai,hbi]
        cases b <;> cases c <;> cases f i <;> rfl
      · rw [ha.symm.apply (.inr (j,c)) (.inr (i,b)), hb.symm.apply (.inr (j,c ^^ f j)) (.inr (i,b ^^ f i))]
        exact (hs j i hgt c b).trans ((congrArg asReal (hf j i hgt c b)).trans (ht j i hgt _ _).symm))
  refine ⟨m,Equiv.refl _,Equiv.refl _,rest,attach,inner,signs s,signs t,hsigns,?_,?_,fun _ _ => rfl⟩
  · rintro (r | ⟨i,b⟩) (q | ⟨j,c⟩)
    · exact (asReal_asBit (ha.zero_or_one _ _)).symm
    · exact har r j c
    · rw [ha.symm.apply (Sum.inl q)]
      exact har q i b
    · change A (.inr (i,b)) (.inr (j,c)) =
        asReal (if i = j then (b != c) && inner i else (b ^^ matchingOrientation (signs s) i j) == c)
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · rw [if_neg (ne_of_lt hlt),sign_linkAt,hs i j hlt,link_match _ (hlinks i j hlt).1]
      · rw [if_pos rfl,hai]
      · rw [if_neg (ne_of_gt hgt),sign_linkAt,ha.symm.apply (.inr (j,c)),hs j i hgt,
            link_match _ (hlinks j i hgt).1,linkAt_symm s i j]
        cases b <;> cases c <;> cases (linkAt s i j).2 <;> rfl
  · rintro (r | ⟨i,b⟩) (q | ⟨j,c⟩)
    · exact (hrest r q).symm.trans (asReal_asBit (ha.zero_or_one _ _)).symm
    · exact hbr r j c
    · rw [hb.symm.apply (Sum.inl q)]
      exact hbr q i b
    · change B (.inr (i,b)) (.inr (j,c)) =
        asReal (if i = j then (b != c) && inner i else (b ^^ matchingOrientation (signs t) i j) == c)
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · rw [if_neg (ne_of_lt hlt),sign_linkAt,ht i j hlt,link_match _ (hlinks i j hlt).2]
      · rw [if_pos rfl,hbi]
      · rw [if_neg (ne_of_gt hgt),sign_linkAt,hb.symm.apply (.inr (j,c)),ht j i hgt,
            link_match _ (hlinks j i hgt).2,linkAt_symm t i j]
        cases b <;> cases c <;> cases (linkAt t i j).2 <;> rfl

/-- Independent vertex labelings can exhibit the three uniform two-vertex
blocks together with the integral rows and columns. -/
def ThreePairAverageForm (X : Matrix V V ℝ) : Prop :=
  ∃ (m : ℕ) (a b : V ≃ PairedVertices m), ∀ i j, X i j = pairAverage m (a i) (b j)

omit [Fintype V] [DecidableEq V] in
theorem OppositeParityConfiguration.hasThreePairAverageForm {A B X : Matrix V V ℝ}
    (h : OppositeParityConfiguration A B X) : ThreePairAverageForm X := by
  obtain ⟨m,a,b,_,_,_,_,_,_,_,_,hw⟩ := h
  exact ⟨m,a,b,hw⟩

/-- For nonisomorphic fractionally isomorphic graphs, identifying the three
averaging blocks suffices to recover the full opposite-parity configuration. -/
theorem oppositeParity_of_threePairAverage {A B X : Matrix V V ℝ}
    (ha : A.IsAdjMatrix) (hb : B.IsAdjMatrix) (hn : ¬ Isomorphic A B)
    (h : Feasible A B X) (hw : ThreePairAverageForm X) :
    OppositeParityConfiguration A B X := by
  obtain ⟨m,a,b,hw⟩ := hw
  let A' : Matrix (PairedVertices m) (PairedVertices m) ℝ := fun i j => A (a.symm i) (a.symm j)
  let B' : Matrix (PairedVertices m) (PairedVertices m) ℝ := fun i j => B (b.symm i) (b.symm j)
  have ha' : A'.IsAdjMatrix :=
    ⟨fun i j => ha.zero_or_one _ _, Matrix.ext fun _ _ => ha.symm.apply _ _,
      fun _ => ha.apply_diag _⟩
  have hb' : B'.IsAdjMatrix :=
    ⟨fun i j => hb.zero_or_one _ _, Matrix.ext fun _ _ => hb.symm.apply _ _,
      fun _ => hb.apply_diag _⟩
  have hn' : ¬ Isomorphic A' B' := by
    rintro ⟨p,hp⟩
    apply hn
    refine ⟨a.trans (p.trans b.symm), fun i j => ?_⟩
    simpa [A',B'] using hp (a i) (a j)
  have hmul : A' * pairAverage m = pairAverage m * B' := by
    ext i j
    have he := congrFun (congrFun h.2 (a.symm i)) (b.symm j)
    simp only [Matrix.mul_apply] at he ⊢
    calc
      _ = ∑ k : V, A' i (a k) * pairAverage m (a k) j :=
        (Equiv.sum_comp a (fun k => A' i k * pairAverage m k j)).symm
      _ = ∑ k : V, A (a.symm i) k * X k (b.symm j) := by simp [A',hw]
      _ = ∑ k : V, X (a.symm i) k * B k (b.symm j) := he
      _ = ∑ k : V, pairAverage m i (b k) * B' (b k) j := by simp [B',hw]
      _ = _ := Equiv.sum_comp b (fun k => pairAverage m i k * B' k j)
  obtain ⟨k,c,d,rest,attach,internal,s,t,hst,hA,hB,hX⟩ :=
    oppositeParity_of_pairAverage ha' hb' hn' ⟨pairAverage_ds m,hmul⟩
  refine ⟨k,a.trans c,b.trans d,rest,attach,internal,s,t,hst,?_,?_,?_⟩
  · intro i j
    simpa [A'] using hA (a i) (a j)
  · intro i j
    simpa [B'] using hB (b i) (b j)
  · intro i j
    simpa only [Equiv.trans_apply, hw] using hX (a i) (b j)

end FractionalDeficit
