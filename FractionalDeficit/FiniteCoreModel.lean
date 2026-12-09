import FractionalDeficit.SmallGraphs

namespace FractionalDeficit.FiniteCore

abbrev Swaps (n : ℕ) := List (Fin n × Fin n)

def permutation {n : ℕ} : Swaps n → Equiv.Perm (Fin n)
  | [] => Equiv.refl _
  | (i,j) :: rest => (Equiv.swap i j).trans (permutation rest)

def edge {n : ℕ} (code : ℕ) (i j : Fin n) : Bool :=
  Local.edge (BitVec.ofNat 15 code) i j

def related {n : ℕ} (code : ℕ) (i j : Fin n) : Bool :=
  i == j || edge code i j

def goodPartition (n code : ℕ) : Bool :=
  let vs := List.finRange n
  vs.all (fun i => vs.any (fun j => i != j && related code i j)) &&
  vs.all (fun i => vs.all (fun j => vs.all (fun k =>
    !(related code i j && related code j k) || related code i k)))

def countInto {n : ℕ} (part a : ℕ) (c i : Fin n) : ℕ :=
  ((List.finRange n).filter fun j => related part c j && edge a i j).length

def equitable (n part a : ℕ) : Bool :=
  let vs := List.finRange n
  vs.all fun c => vs.all fun i => vs.all fun j =>
    !related part i j || countInto part a c i == countInto part a c j

def triangleCount (n a : ℕ) : ℕ :=
  let vs := List.finRange n
  (vs.map fun i => (vs.map fun j =>
    (vs.filter fun k => edge a i j && edge a j k && edge a k i).length).sum).sum

def signature (n part a : ℕ) : ℕ × List ℕ :=
  (triangleCount n a, (List.finRange n).flatMap fun c =>
    (List.finRange n).map fun i => countInto part a c i)

structure Layout (n : ℕ) where
  partition : ℕ
  representatives : List (ℕ × ℕ)
  maps : List (ℕ × Swaps n)

abbrev Normalization (n : ℕ) := ℕ × ℕ × Swaps n

def RelabelCheck {n : ℕ} (f g : Fin n → Fin n → Bool) (p : Equiv.Perm (Fin n)) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j => f i j == g (p i) (p j)

def verifyPartition (n : ℕ) (ls : List (Layout n)) (ns : List (Normalization n)) (code : ℕ) : Bool :=
  !goodPartition n code || ns.any (fun (raw,index,swaps) =>
    raw == code && (match ls[index]? with
      | none => false
      | some layout => RelabelCheck (related code) (related layout.partition) (permutation swaps)))

def packSignature (s : ℕ × List ℕ) : ℕ :=
  s.2.foldl (fun acc degree => 8 * acc + degree) s.1

def canonical {n : ℕ} (l : Layout n) (a : ℕ) : ℕ :=
  let key := packSignature (signature n l.partition a)
  ((l.representatives.find? fun entry => key == entry.1).map Prod.snd).getD 0

def verifyGraph (n : ℕ) (l : Layout n) (a : ℕ) : Bool :=
  !equitable n l.partition a || l.maps.any (fun (raw,swaps) =>
    raw == a && (List.finRange n).all (fun i => related l.partition i (permutation swaps i)) &&
      RelabelCheck (edge a) (edge (canonical l a)) (permutation swaps))

end FractionalDeficit.FiniteCore
