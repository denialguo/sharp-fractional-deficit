import FractionalDeficit.Shape
import Std.Tactic.BVDecide

open Matrix Finset
open scoped BigOperators

namespace FractionalDeficit.Local

def edge {k w : ℕ} (a : BitVec w) (i j : Fin k) : Bool :=
  if i.val = j.val then false else a.getLsbD (address i j)

noncomputable def graphCode (k : ℕ) (M : Matrix (Fin k) (Fin k) ℝ) : BitVec ((pairs k).filter (fun ij => ij.1 < ij.2)).length := by
  classical
  exact (BitVec.ofBoolListLE (((pairs k).filter fun ij => ij.1 < ij.2).map
    fun ij => (if M ij.1 ij.2 = 1 then true else false))).cast (List.length_map _)

theorem edge_symm {k w : ℕ} (a : BitVec w) (i j : Fin k) :
    edge a j i = edge a i j := by
  simp [edge, address, min_comm, max_comm, eq_comm]

private theorem graphCode_correct {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ)
    (h : IsAdjMatrix M)
    (hpos : ∀ i j : Fin k, i < j →
      ((pairs k).filter (fun ij => ij.1 < ij.2))[address i j]? = some (i,j)) (i j : Fin k) :
    (if edge (graphCode k M) i j then (1 : ℝ) else 0) = M i j := by
  wlog hij : i ≤ j generalizing i j
  · rw [← edge_symm, ← h.symm.apply i j]
    exact this j i (le_of_not_ge hij)
  by_cases he : i = j
  · subst j
    simp [edge, h.apply_diag]
  have hlt : i < j := lt_of_le_of_ne hij he
  have hlv : i.val < j.val := hlt
  have hne : i.val ≠ j.val := ne_of_lt hlv
  have hg := hpos i j hlt
  unfold graphCode edge
  simp only [hne, if_false, BitVec.getLsbD_cast, BitVec.getLsb_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_map,
    hg, Option.map_some, Option.getD_some]
  rcases h.zero_or_one i j with h0 | h1
  · simp [h0]
  · simp [h1]

theorem encode4 (M : Matrix (Fin 4) (Fin 4) ℝ) (h : IsAdjMatrix M) (i j : Fin 4) :
    (if edge (graphCode 4 M) i j then (1 : ℝ) else 0) = M i j :=
  graphCode_correct M h (by decide) i j

theorem encode5 (M : Matrix (Fin 5) (Fin 5) ℝ) (h : IsAdjMatrix M) (i j : Fin 5) :
    (if edge (graphCode 5 M) i j then (1 : ℝ) else 0) = M i j :=
  graphCode_correct M h (by decide) i j

theorem encode6 (M : Matrix (Fin 6) (Fin 6) ℝ) (h : IsAdjMatrix M) (i j : Fin 6) :
    (if edge (graphCode 6 M) i j then (1 : ℝ) else 0) = M i j :=
  graphCode_correct M h (by decide) i j

theorem cast_decode {k w : ℕ} (a : BitVec w) (i j : Fin k) :
    (decode k a.toNat i j : ℝ) = if edge a i j then 1 else 0 := by
  unfold decode edge
  split <;> simp [BitVec.testBit_toNat]

def tally {k w : ℕ} (a : BitVec w) (i : Fin k) : BitVec 3 :=
  ((List.finRange k).map fun j => (if edge a i j then (1 : BitVec 3) else 0)).sum

theorem equal_tally {k w : ℕ} (a b : BitVec w) (i : Fin k)
    (h : (∑ j : Fin k, (if edge a i j then (1 : ℝ) else 0)) =
        ∑ j : Fin k, (if edge b i j then (1 : ℝ) else 0)) : tally a i = tally b i := by
  have hn : (∑ j : Fin k, (if edge a i j then (1 : ℕ) else 0)) =
      ∑ j : Fin k, (if edge b i j then (1 : ℕ) else 0) := by exact_mod_cast h
  have hl (xs : List ℕ) :
      BitVec.ofNat 3 xs.sum = (xs.map (BitVec.ofNat 3)).sum := by
    induction xs with
    | nil => rfl
    | cons j xs h => simp [List.sum_cons, BitVec.ofNat_add, h]
  have hs (q : BitVec w) :
      BitVec.ofNat 3 (∑ j : Fin k, (if edge q i j then (1 : ℕ) else 0)) = tally q i := by
    rw [← List.toFinset_finRange k, List.sum_toFinset _ (List.nodup_finRange k), hl]
    simp [tally, List.map_map, Function.comp_def, apply_ite (BitVec.ofNat 3)]
  rw [← hs a, ← hs b, hn]

def rowDiff {k w : ℕ} (a b : BitVec w) (i : Fin k) : Bool :=
  (List.finRange k).any fun j => edge a i j != edge b i j

theorem rowDiff_iff {k w : ℕ} (a b : BitVec w) (i : Fin k) :
    rowDiff a b i = true ↔ ∃ j : Fin k, edge a i j ≠ edge b i j := by
  simp [rowDiff]

def trim (a : BitVec 10) : BitVec 6 :=
  BitVec.ofBoolListLE [a.getLsbD 0,a.getLsbD 1,a.getLsbD 2,a.getLsbD 4,
    a.getLsbD 5,a.getLsbD 7]

theorem trim_edge (a : BitVec 10) (i j : Fin 4) :
    edge (trim a) i j = edge a i.castSucc j.castSucc := by
  fin_cases i <;> fin_cases j <;>
    simp [trim, edge, address, Fin.lt_def, Fin.castSucc, min_def, max_def,
      ← BitVec.getLsbD_eq_getElem, show (3 : Fin 4).val = 3 by rfl] <;> rfl

abbrev balancedActive4 (a b : BitVec 6) : Prop :=
  (∀ i : Fin 4, tally a i = tally b i) ∧ (∀ i : Fin 4, rowDiff a b i = true)

def squareSwap (a b : BitVec 6) (j : Fin 4) : Prop :=
  j ≠ 0 ∧ edge a (0 : Fin 4) j = edge b (0 : Fin 4) j ∧
    ∀ u v : Fin 4, edge a u v = edge b (Equiv.swap 0 j u) (Equiv.swap 0 j v)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem square_check : ∀ a b : Fin 64,
    balancedActive4 (BitVec.ofFin a) (BitVec.ofFin b) →
    squareSwap (BitVec.ofFin a) (BitVec.ofFin b) 1 ∨
    squareSwap (BitVec.ofFin a) (BitVec.ofFin b) 2 ∨
    squareSwap (BitVec.ofFin a) (BitVec.ofFin b) 3 := by
  unfold balancedActive4 squareSwap
  decide

theorem square_swap_exists (a b : BitVec 6) (h : balancedActive4 a b) :
    squareSwap a b 1 ∨ squareSwap a b 2 ∨ squareSwap a b 3 :=
  square_check a.toFin b.toFin h

end FractionalDeficit.Local
