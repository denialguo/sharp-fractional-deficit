import FractionalDeficit.CoreTrace

open Matrix Finset

namespace FractionalDeficit

private abbrev PairCore := Fin 3 × Bool

private def coreEdge (inside : Fin 3 → Bool) (s : Bool × Bool × Bool) (i j : PairCore) : Bool :=
  pairedAdjacency (m := 0) (fun k => Fin.elim0 k) (fun k => Fin.elim0 k) inside s (.inr i) (.inr j)

private def coreCount (inside : Fin 3 → Bool) (s : Bool × Bool × Bool) : ℕ :=
  ∑ i : PairCore, ∑ j : PairCore, ∑ k : PairCore,
    if coreEdge inside s i j && coreEdge inside s j k && coreEdge inside s k i then 1 else 0

private def coreMatrix (inside : Fin 3 → Bool) (s : Bool × Bool × Bool) : Matrix PairCore PairCore ℝ :=
  fun i j => if coreEdge inside s i j then 1 else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem core_count_check : ∀ (a b c : Bool) (s : Bool × Bool × Bool),
    coreCount ![a,b,c] s = (if matchingParity s then 0 else 12) := by
  decide

private theorem core_trace (inside : Fin 3 → Bool) (s : Bool × Bool × Bool) :
    trace ((coreMatrix inside s)^3) = if matchingParity s then 0 else 12 := by
  have hi : inside = ![inside 0,inside 1,inside 2] := by
    funext i
    fin_cases i <;> rfl
  have hc := core_count_check (inside 0) (inside 1) (inside 2) s
  rw [← hi] at hc
  have hcount : trace ((coreMatrix inside s)^3) = (coreCount inside s : ℝ) := by
    let M := coreMatrix inside s
    have cube : M^3 = M*M*M := by simpa only [pow_two] using pow_succ M 2
    change trace (M^3) = _
    simp only [cube,trace,Matrix.diag,Matrix.mul_apply,sum_mul,coreCount,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    cases hij : coreEdge inside s i j <;> cases hjk : coreEdge inside s j k <;>
      cases hki : coreEdge inside s k i <;> norm_num [M,coreMatrix,hij,hjk,hki]
  rw [hcount,hc]
  cases matchingParity s <;> norm_num

private noncomputable def coreEquiv (m : ℕ) : PairCore ≃ MixedVertices (pairAverage m) :=
  Equiv.ofBijective (fun i => ⟨.inr i,by norm_num [pairAverage]⟩) (by
    constructor
    · intro i j h
      exact Sum.inr.inj (congrArg Subtype.val h)
    · rintro ⟨(i|i),hi⟩
      · exact (hi (by simp [pairAverage])).elim
      · exact ⟨i,rfl⟩)

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A B X : Matrix V V ℝ}

/-- Opposite parity produces distinct cube traces, even in the presence of
arbitrary common singleton vertices. -/
theorem oppositeParity_cube_traces_ne (ha : A.IsAdjMatrix) (hb : B.IsAdjMatrix)
    (h : OppositeParityConfiguration A B X) : trace (A^3) ≠ trace (B^3) := by
  classical
  obtain ⟨m,a,b,r,c,d,s,t,hst,hA,hB,_⟩ := h
  let Y := pairAverage m
  let C := A.submatrix a.symm a.symm
  let E := B.submatrix b.symm b.symm
  have hC : ∀ i j, C i j = if pairedAdjacency r c d s i j then 1 else 0 := by
    intro i j
    simpa [C] using hA (a.symm i) (a.symm j)
  have hE : ∀ i j, E i j = if pairedAdjacency r c d t i j then 1 else 0 := by
    intro i j
    simpa [E] using hB (b.symm i) (b.symm j)
  have hconfig : OppositeParityConfiguration C E Y :=
    ⟨m,Equiv.refl _,Equiv.refl _,r,c,d,s,t,hst,hC,hE,fun _ _ => rfl⟩
  have hpos (i : PairedVertices m) : 0 < Y i i := by
    cases i <;> norm_num [Y,pairAverage]
  have adj (M : Matrix V V ℝ) (hm : M.IsAdjMatrix) (e : PairedVertices m ≃ V) :
      (M.submatrix e e).IsAdjMatrix :=
    ⟨fun i j => hm.zero_or_one _ _,ext fun i j => hm.symm.apply _ _,fun i => hm.apply_diag _⟩
  have hd := mixedRestriction_cube_trace_sub (adj A ha a.symm) (adj B hb b.symm)
    (oppositeParity_feasible hconfig) hpos
  let e := coreEquiv m
  have hcoreC : (mixedRestriction Y C).submatrix e e = coreMatrix d s := by
    ext i j
    change C (.inr i) (.inr j) = _
    rw [hC]
    rfl
  have hcoreE : (mixedRestriction Y E).submatrix e e = coreMatrix d t := by
    ext i j
    change E (.inr i) (.inr j) = _
    rw [hE]
    rfl
  have hdiff : trace ((coreMatrix d s)^3) - trace ((coreMatrix d t)^3) =
      trace (A^3) - trace (B^3) := by
    rw [← hcoreC,← hcoreE,trace_cube_submatrix_equiv,trace_cube_submatrix_equiv,hd]
    exact congrArg₂ (· - ·) (trace_cube_submatrix_equiv A a.symm) (trace_cube_submatrix_equiv B b.symm)
  intro hz
  rw [hz,sub_self,sub_eq_zero,core_trace,core_trace] at hdiff
  cases hs : matchingParity s <;> cases ht : matchingParity t <;> simp [hs,ht] at hst hdiff

theorem oppositeParity_nonisomorphic (ha : A.IsAdjMatrix) (hb : B.IsAdjMatrix)
    (h : OppositeParityConfiguration A B X) : ¬ Isomorphic A B := by
  rintro ⟨p,hp⟩
  have he : A = B.submatrix p p := Matrix.ext hp
  apply oppositeParity_cube_traces_ne ha hb h
  rw [he,trace_cube_submatrix_equiv]

end FractionalDeficit
