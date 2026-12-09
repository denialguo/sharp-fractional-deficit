import FractionalDeficit.FiniteCoreModel

namespace FractionalDeficit.FiniteCore

/-- A binary cover of the possible edge masks. A pruned node records an
obstruction that applies to every completion of its assigned bits. -/
inductive Cover (α : Type) where
  | split (bit : ℕ) (zero one : Cover α)
  | full
  | prune (obstruction : α)

def Cover.check (width : ℕ) (accept : ℕ → Bool) (reject : α → ℕ → ℕ → Bool) :
    Cover α → ℕ → ℕ → Bool
  | .split bit zero one, pos, neg =>
    check width accept reject zero pos (neg ||| 2^bit) &&
      check width accept reject one (pos ||| 2^bit) neg
  | .full, pos, neg => (pos ||| neg == 2^width - 1) && accept pos
  | .prune witness, pos, neg => reject witness pos neg

theorem Cover.check_split {width : ℕ} {accept : ℕ → Bool} {reject : α → ℕ → ℕ → Bool}
    {bit pos neg : ℕ} {zero one : Cover α}
    (hz : zero.check width accept reject pos (neg ||| 2^bit) = true)
    (ho : one.check width accept reject (pos ||| 2^bit) neg = true) :
    (Cover.split bit zero one).check width accept reject pos neg = true := by
  simp only [Cover.check,hz,ho,Bool.and_self]

private def Known (pos neg a : ℕ) : Prop :=
  ∀ bit, (pos.testBit bit = true → a.testBit bit = true) ∧
    (neg.testBit bit = true → a.testBit bit = false)

private theorem empty_known (a : ℕ) : Known 0 0 a := by
  simp [Known]

private theorem known_zero {pos neg a bit : ℕ} (h : Known pos neg a)
    (hb : a.testBit bit = false) : Known pos (neg ||| 2^bit) a := by
  intro j
  refine ⟨(h j).1, ?_⟩
  simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
  rintro (hj | rfl)
  · exact (h j).2 hj
  · exact hb

private theorem known_one {pos neg a bit : ℕ} (h : Known pos neg a)
    (hb : a.testBit bit = true) : Known (pos ||| 2^bit) neg a := by
  intro j
  refine ⟨?_, (h j).2⟩
  simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
  rintro (hj | rfl)
  · exact (h j).1 hj
  · exact hb

private theorem determined {width pos neg a : ℕ} (ha : a < 2^width)
    (hk : Known pos neg a) (hc : pos ||| neg = 2^width - 1) : a = pos := by
  apply Nat.eq_of_testBit_eq
  intro j
  have h := congrArg (fun b : ℕ => b.testBit j) hc
  simp only [Nat.testBit_or,Nat.testBit_two_pow_sub_one] at h
  cases hp : pos.testBit j
  · by_cases hj : j < width
    · have hz : neg.testBit j = true := by simpa [hp,hj] using h
      exact (hk j).2 hz
    · exact Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  · exact (hk j).1 hp

private theorem Cover.sound (width : ℕ) (accept : ℕ → Bool)
    (reject : α → ℕ → ℕ → Bool)
    (reject_sound : ∀ witness pos neg a, reject witness pos neg = true →
      Known pos neg a → accept a = true)
    (tree : Cover α) {a pos neg : ℕ} (ha : a < 2^width) (hk : Known pos neg a)
    (hc : tree.check width accept reject pos neg = true) : accept a = true := by
  induction tree generalizing pos neg with
  | split bit zero one hzero hone =>
    simp only [Cover.check,Bool.and_eq_true] at hc
    cases h : a.testBit bit
    · exact hzero (known_zero hk h) hc.1
    · exact hone (known_one hk h) hc.2
  | full =>
    simp only [Cover.check,Bool.and_eq_true,beq_iff_eq] at hc
    rw [determined ha hk hc.1]
    exact hc.2
  | prune witness => exact reject_sound witness pos neg a hc hk

inductive PartitionObstruction (n : ℕ) where
  | isolated (i : Fin n)
  | transitive (i j k : Fin n)

private def possibleEdge {n : ℕ} (neg : ℕ) (i j : Fin n) : Bool :=
  (i != j) && !(edge neg i j)

def partitionReject {n : ℕ} : PartitionObstruction n → ℕ → ℕ → Bool
  | .isolated i, _, neg => (List.finRange n).all fun j => i == j || edge neg i j
  | .transitive i j k, pos, neg =>
    related pos i j && related pos j k && edge neg i k

abbrev CountObstruction (n : ℕ) := Fin n × Fin n × Fin n

private def upperCount {n : ℕ} (part neg : ℕ) (c i : Fin n) : ℕ :=
  ((List.finRange n).filter fun j => related part c j && possibleEdge neg i j).length

def countReject {n : ℕ} (part : ℕ) : CountObstruction n → ℕ → ℕ → Bool
  | (c,i,j), pos, neg =>
    related part i j && decide (upperCount part neg c j < countInto part pos c i)

private theorem edge_on {n pos neg a : ℕ} (h : Known pos neg a) (i j : Fin n)
    (he : edge pos i j = true) : edge a i j = true := by
  unfold edge Local.edge at he ⊢
  split at he <;> rename_i hdiag
  · contradiction
  · rw [if_neg hdiag]
    simp only [← BitVec.testBit_toNat,BitVec.toNat_ofNat,Nat.testBit_mod_two_pow,
      Bool.and_eq_true] at he ⊢
    exact ⟨he.1,(h _).1 he.2⟩

private theorem edge_off {n pos neg a : ℕ} (h : Known pos neg a) (i j : Fin n)
    (he : edge neg i j = true) : related a i j = false := by
  unfold edge Local.edge at he
  split at he <;> rename_i hdiag
  · contradiction
  · have hne : i ≠ j := fun heq => hdiag (congrArg Fin.val heq)
    simp only [← BitVec.testBit_toNat,BitVec.toNat_ofNat,Nat.testBit_mod_two_pow,
      Bool.and_eq_true] at he
    have hbit : (BitVec.ofNat 15 a).getLsbD (Local.address i j) = false := by
      rw [← BitVec.testBit_toNat,BitVec.toNat_ofNat,Nat.testBit_mod_two_pow,(h _).2 he.2,Bool.and_false]
    simp [related,hne,edge,Local.edge,hdiag,hbit]

private theorem related_on {n pos neg a : ℕ} (h : Known pos neg a) (i j : Fin n)
    (he : related pos i j = true) : related a i j = true := by
  simp only [related,Bool.or_eq_true] at he ⊢
  exact he.imp id (edge_on h i j)

private theorem edge_possible {n pos neg a : ℕ} (h : Known pos neg a) (i j : Fin n)
    (he : edge a i j = true) : possibleEdge neg i j = true := by
  have hne : i ≠ j := by
    rintro rfl
    simp [edge,Local.edge] at he
  have hoff : edge neg i j = false := Bool.eq_false_iff.mpr fun hp => by
    have := edge_off h i j hp
    simp [related,he] at this
  simp [possibleEdge,hne,hoff]

private theorem partitionReject_sound {n : ℕ} {witness : PartitionObstruction n} {pos neg a : ℕ}
    (hr : partitionReject witness pos neg = true) (hk : Known pos neg a) :
    goodPartition n a = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [goodPartition,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    List.mem_finRange,true_implies] at h
  cases witness with
  | isolated i =>
    simp only [partitionReject,List.all_eq_true,List.mem_finRange,true_implies,
      Bool.or_eq_true,beq_iff_eq] at hr
    obtain ⟨j,_,hj⟩ := h.1 i
    have hne : i ≠ j := by simpa using hj.1
    have hf := edge_off hk i j ((hr j).resolve_left hne)
    rw [hj.2] at hf
    contradiction
  | transitive i j k =>
    simp only [partitionReject,Bool.and_eq_true] at hr
    have htrans := h.2 i j k
    simp [related_on hk i j hr.1.1,related_on hk j k hr.1.2,edge_off hk i k hr.2] at htrans

private theorem filter_length_mono {l : List α} {p q : α → Bool}
    (h : ∀ x, p x = true → q x = true) : (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x
    · cases hq : q x <;> simp [List.filter_cons,hp,hq,ih,ih.trans (Nat.le_succ _)]
    · simp [List.filter_cons,hp,h x hp,ih]

private theorem countReject_sound {n : ℕ} {part : ℕ} {witness : CountObstruction n} {pos neg a : ℕ}
    (hr : countReject part witness pos neg = true) (hk : Known pos neg a) :
    equitable n part a = false := by
  obtain ⟨c,i,j⟩ := witness
  simp only [countReject,Bool.and_eq_true,decide_eq_true_eq] at hr
  have hlo : countInto part pos c i ≤ countInto part a c i := by
    apply filter_length_mono
    intro k h
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨h.1,edge_on hk i k h.2⟩
  have hhi : countInto part a c j ≤ upperCount part neg c j := by
    apply filter_length_mono
    intro k h
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨h.1,edge_possible hk j k h.2⟩
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [equitable,List.all_eq_true,List.mem_finRange,true_implies] at h
  have he := h c i j
  simp only [hr.1,Bool.not_true,Bool.false_or,beq_iff_eq] at he
  omega

theorem partition_coverage {n width : ℕ} (ls : List (Layout n)) (ns : List (Normalization n))
    (t : Cover (PartitionObstruction n))
    (h : t.check width (verifyPartition n ls ns) partitionReject 0 0 = true)
    (a : Fin (2^width)) : verifyPartition n ls ns a.val = true := by
  apply Cover.sound _ _ _ _ t a.isLt (empty_known a.val) h
  intro witness pos neg code hr hk
  simp [verifyPartition,partitionReject_sound hr hk]

theorem graph_coverage {n width : ℕ} (l : Layout n) (t : Cover (CountObstruction n))
    (h : t.check width (verifyGraph n l) (countReject l.partition) 0 0 = true)
    (a : Fin (2^width)) : verifyGraph n l a.val = true := by
  apply Cover.sound _ _ _ _ t a.isLt (empty_known a.val) h
  intro witness pos neg code hr hk
  simp [verifyGraph,countReject_sound hr hk]

end FractionalDeficit.FiniteCore
