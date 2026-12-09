import FractionalDeficit.CertificateData
import FractionalDeficit.DegreeData

open Matrix Finset
open scoped BigOperators

namespace FractionalDeficit.Local

def matchEntry {w : ℕ} (a b : BitVec w) (e : Entry) : Bool :=
  a.toNat == e.1 && b.toNat == e.2.1

abbrev fiveActive (a b : BitVec 10) : Prop :=
  (∀ i : Fin 5, tally a i = tally b i) ∧ (∀ i : Fin 5, rowDiff a b i = true)

abbrev squareWitness (a b : BitVec 10) : Prop :=
  balancedActive4 (trim a) (trim b) ∧
  (∀ i : Fin 5, edge a i (4 : Fin 5) = edge b i (4 : Fin 5)) ∧
  ∃ j : Fin 4, j ≠ 0 ∧ edge (trim a) (0 : Fin 4) j = edge (trim b) (0 : Fin 4) j ∧
    edge a (0 : Fin 5) (4 : Fin 5) ≠ edge a j.castSucc (4 : Fin 5)

def centerPattern (a b : BitVec 15) : Prop :=
  ∀ i j : Fin 6, i < j →
    if i.val < 2 ∧ 2 ≤ j.val then
      edge a i j = decide ((i.val = 0) = (j.val < 4)) ∧
        edge b i j = !decide ((i.val = 0) = (j.val < 4))
    else edge a i j = edge b i j

private def key5 (a : BitVec 10) : ℕ :=
  (tally a (0 : Fin 5)).toNat + 8 * (tally a (1 : Fin 5)).toNat +
  64 * (tally a (2 : Fin 5)).toNat + 512 * (tally a (3 : Fin 5)).toNat +
  4096 * (tally a (4 : Fin 5)).toNat

private def DegreeTree.lookup (key : ℕ) : DegreeTree → List (Fin 1024)
  | .empty => []
  | .node n codes left right =>
    if key < n then lookup key left else if key = n then codes else lookup key right

private def DegreeTree.all (p : List (Fin 1024) → Bool) : DegreeTree → Bool
  | .empty => true
  | .node _ codes left right => p codes && all p left && all p right

private theorem DegreeTree.lookup_ok (p : List (Fin 1024) → Bool) (hp : p [] = true)
    (t : DegreeTree) (k : ℕ) (ht : t.all p = true) : p (t.lookup k) = true := by
  induction t with
  | empty => exact hp
  | node n cs l r ihl ihr =>
    simp only [DegreeTree.all, Bool.and_eq_true] at ht
    simp only [DegreeTree.lookup]
    split
    · exact ihl ht.1.2
    · split
      · exact ht.1.1
      · exact ihr ht.2

private def lookup5 (a : BitVec 10) : List (Fin 1024) :=
  degreeBuckets.lookup (key5 a)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem every_code_bucket : ∀ a : Fin 1024,
    (lookup5 (BitVec.ofFin a)).contains a = true := by
  decide

private theorem tally_last (a : BitVec 10) (i : Fin 4) :
    tally a i.castSucc = tally (trim a) i +
      (if edge a i.castSucc (4 : Fin 5) then 1 else 0) := by
  have hl : List.finRange 5 = (List.finRange 4).map Fin.castSucc ++ [4] := by decide
  have hs {xs : List (BitVec 3)} (b : BitVec 3) :
      (xs ++ [b]).sum = xs.sum + b := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih, BitVec.add_assoc]
  conv_lhs => unfold tally; rw [hl]
  simp [List.map_append, hs, List.map_map, Function.comp_def, trim_edge, tally]

private theorem square_tallies (a b : BitVec 10) (h : squareWitness a b) :
    ∀ i : Fin 5, tally a i = tally b i := by
  intro i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · unfold tally
    congr 2
    funext j
    exact congrArg (fun b : Bool => if b then (1 : BitVec 3) else 0)
      ((edge_symm a j (4 : Fin 5)).trans ((h.2.1 j).trans (edge_symm b j (4 : Fin 5)).symm))
  · rw [tally_last, tally_last, h.1.1, h.2.1]

private instance patternDecidable (a b : BitVec 10) :
    Decidable (fiveActive a b ∨ squareWitness a b) := by
  unfold fiveActive squareWitness balancedActive4
  infer_instance

private def bucketOK (codes : List (Fin 1024)) : Bool :=
  codes.all fun a => codes.all fun b =>
    let a := BitVec.ofFin a
    let b := BitVec.ofFin b
    if fiveActive a b ∨ squareWitness a b then
      entries5.any (matchEntry a b) || entries5.any (matchEntry b a)
    else true

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem all_buckets_ok : degreeBuckets.all bucketOK = true := by
  decide

theorem coverage5 (a b : BitVec 10) (h : fiveActive a b ∨ squareWitness a b) :
    entries5.any (matchEntry a b) = true ∨ entries5.any (matchEntry b a) = true := by
  have hd : ∀ i : Fin 5, tally a i = tally b i := h.elim And.left (square_tallies a b)
  have he : lookup5 a = lookup5 b := by
    unfold lookup5 key5
    simp only [hd]
  have ha : a.toFin ∈ lookup5 a := List.contains_iff_mem.mp (every_code_bucket a.toFin)
  have hb : b.toFin ∈ lookup5 b := List.contains_iff_mem.mp (every_code_bucket b.toFin)
  rw [← he] at hb
  have hh := DegreeTree.lookup_ok bucketOK rfl degreeBuckets (key5 a) all_buckets_ok
  have hh := List.all_eq_true.mp (List.all_eq_true.mp hh a.toFin ha) b.toFin hb
  change (if fiveActive a b ∨ squareWitness a b then
    entries5.any (matchEntry a b) || entries5.any (matchEntry b a) else true) = true at hh
  simpa [h] using hh

private def free (a : BitVec 15) : BitVec 7 :=
  BitVec.ofBoolListLE [a.getLsbD 0, a.getLsbD 9, a.getLsbD 10, a.getLsbD 11,
    a.getLsbD 12, a.getLsbD 13, a.getLsbD 14]

private def expand (x : BitVec 7) (flip : Bool) : BitVec 15 :=
  BitVec.ofBoolListLE [x.getLsbD 0, !flip, !flip, flip, flip, flip, flip, !flip, !flip,
    x.getLsbD 1, x.getLsbD 2, x.getLsbD 3, x.getLsbD 4, x.getLsbD 5, x.getLsbD 6]

private theorem center_expansion (a b : BitVec 15) (h : centerPattern a b) :
    a = expand (free a) false ∧ b = expand (free a) true := by
  have h0 := h 0 1 (by decide)
  change a.getLsbD 0 = b.getLsbD 0 at h0
  have h1 := h 0 2 (by decide)
  change a.getLsbD 1 = true ∧ b.getLsbD 1 = false at h1
  have h2 := h 0 3 (by decide)
  change a.getLsbD 2 = true ∧ b.getLsbD 2 = false at h2
  have h3 := h 0 4 (by decide)
  change a.getLsbD 3 = false ∧ b.getLsbD 3 = true at h3
  have h4 := h 0 5 (by decide)
  change a.getLsbD 4 = false ∧ b.getLsbD 4 = true at h4
  have h5 := h 1 2 (by decide)
  change a.getLsbD 5 = false ∧ b.getLsbD 5 = true at h5
  have h6 := h 1 3 (by decide)
  change a.getLsbD 6 = false ∧ b.getLsbD 6 = true at h6
  have h7 := h 1 4 (by decide)
  change a.getLsbD 7 = true ∧ b.getLsbD 7 = false at h7
  have h8 := h 1 5 (by decide)
  change a.getLsbD 8 = true ∧ b.getLsbD 8 = false at h8
  have h9 := h 2 3 (by decide)
  change a.getLsbD 9 = b.getLsbD 9 at h9
  have h10 := h 2 4 (by decide)
  change a.getLsbD 10 = b.getLsbD 10 at h10
  have h11 := h 2 5 (by decide)
  change a.getLsbD 11 = b.getLsbD 11 at h11
  have h12 := h 3 4 (by decide)
  change a.getLsbD 12 = b.getLsbD 12 at h12
  have h13 := h 3 5 (by decide)
  change a.getLsbD 13 = b.getLsbD 13 at h13
  have h14 := h 4 5 (by decide)
  change a.getLsbD 14 = b.getLsbD 14 at h14
  have ha (i : Fin 15) : a.getLsbD i.val = (expand (free a) false).getLsbD i.val := by
    fin_cases i <;> simp [expand, free, ← BitVec.getLsbD_eq_getElem, h1.1,h2.1,h3.1,h4.1,h5.1,h6.1,
      h7.1,h8.1]
  have hb (i : Fin 15) : b.getLsbD i.val = (expand (free a) true).getLsbD i.val := by
    fin_cases i <;> simp [expand, free, ← BitVec.getLsbD_eq_getElem, ← h0, h1.2,h2.2,h3.2,h4.2,
      h5.2,h6.2,h7.2,h8.2, ← h9, ← h10, ← h11, ← h12, ← h13, ← h14]
  exact ⟨BitVec.eq_of_getLsbD_eq (fun i hi => ha ⟨i,hi⟩), BitVec.eq_of_getLsbD_eq (fun i hi => hb ⟨i,hi⟩)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem all_centers : ∀ x : Fin 128,
    entries6.any (matchEntry (expand (BitVec.ofFin x) false) (expand (BitVec.ofFin x) true)) = true := by
  decide

theorem coverage6 (a b : BitVec 15) (h : centerPattern a b) :
    entries6.any (matchEntry a b) = true := by
  have ⟨ha,hb⟩ := center_expansion a b h
  have hc := all_centers (free a).toFin
  change entries6.any (matchEntry (expand (free a) false) (expand (free a) true)) = true at hc
  rwa [← ha, ← hb] at hc

end FractionalDeficit.Local
