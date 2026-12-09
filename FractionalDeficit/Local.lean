import FractionalDeficit.Basic

open Matrix
open scoped BigOperators

namespace FractionalDeficit.Local

/-- A lexicographic upper-triangle edge address. -/
def address {k : ℕ} (i j : Fin k) : ℕ :=
  let a := min i.val j.val
  let b := max i.val j.val
  a * (2*k-a-1) / 2 + b-a-1

def decode (k code : ℕ) : Matrix (Fin k) (Fin k) ℤ := fun i j =>
  if i.val = j.val then 0 else if code.testBit (address i j) then 1 else 0

abbrev Var (k : ℕ) := Option (Fin k × Fin k)
abbrev Coeff (k : ℕ) := Var k → ℤ
abbrev Row (k : ℕ) := Coeff k × ℤ
abbrev Point (k : ℕ) := Var k → ℝ

def evaluate {k : ℕ} (a : Coeff k) (z : Point k) : ℝ :=
  ∑ v, (a v : ℝ) * z v

def unit {k : ℕ} (i : Var k) : Coeff k := fun j => if i = j then 1 else 0

def y {k : ℕ} (i j : Fin k) : Coeff k := unit (some (i, j))

def t {k : ℕ} : Coeff k := unit none

def row {k : ℕ} (i : Fin k) : Coeff k
  | none => 0
  | some (u,_) => if i = u then 1 else 0

def column {k : ℕ} (j : Fin k) : Coeff k
  | none => 0
  | some (_,v) => if j = v then 1 else 0

def objective (k : ℕ) : Coeff k
  | none => 1
  | some (u,v) => if u = v then -1 else 0

def diff {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℤ) (i j : Fin k) : Coeff k
  | none => 0
  | some (u,v) => (if j = v then A i u else 0) - (if i = u then B v j else 0)

theorem row_eq {k : ℕ} (i : Fin k) : row i = ∑ j, y i j := by
  funext x
  rcases x with (_ | ⟨u,v⟩)
  · simp [row, y, unit, Finset.sum_apply]
  · simp [row, y, unit, Finset.sum_apply, Prod.mk.injEq, ite_and]

theorem column_eq {k : ℕ} (j : Fin k) : column j = ∑ i, y i j := by
  funext x
  rcases x with (_ | ⟨u,v⟩)
  · simp [column, y, unit, Finset.sum_apply]
  · simp [column, y, unit, Finset.sum_apply, Prod.mk.injEq, and_comm (b := j = v), ite_and]

theorem objective_eq (k : ℕ) : objective k = t - ∑ i, y i i := by
  funext x
  rcases x with (_ | ⟨u,v⟩)
  · simp [objective, t, y, unit, Finset.sum_apply]
  · by_cases h : u = v
    · subst v
      simp [objective, t, y, unit, Finset.sum_apply]
    · simp [objective, t, y, unit, Finset.sum_apply, h, Prod.mk.injEq, ite_and]

theorem diff_eq {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℤ) (i j : Fin k) :
    diff A B i j = ∑ s, (A i s • y s j - B s j • y i s) := by
  funext x
  rcases x with (_ | ⟨u,v⟩)
  · simp [diff, y, unit, Finset.sum_apply]
  · simp [diff, y, unit, Finset.sum_apply, Prod.mk.injEq, ite_and, and_comm (b := j = v),
      Finset.sum_sub_distrib, smul_eq_mul, mul_ite]


def swap {k : ℕ} (i j : Fin k) : Coeff k := y i j + y j i - y i i - y j j

def pairs (k : ℕ) : List (Fin k × Fin k) :=
  (List.finRange k).flatMap fun i => (List.finRange k).map fun j => (i,j)

/-- The row order matches the existing integer certificates. -/
def constraints {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℤ) : List (Row k) :=
  (List.finRange k).flatMap (fun i => [(row i, (1 : ℤ)), (column i, 1)]) ++
    [((fun _ => -1), -(k : ℤ))] ++
  (pairs k).flatMap (fun ij =>
    ([(diff A B ij.1 ij.2 + row ij.1, 1),
      (-diff A B ij.1 ij.2 + column ij.2, 1)] : List (Row k))) ++
  ((pairs k).filter fun ij => ij.1 < ij.2).map (fun ij => (swap ij.1 ij.2, (0 : ℤ)))

def selected {k : ℕ} (rows : List (Row k)) (i : ℕ) : Row k :=
  rows[i]?.getD (0, 0)

def scaled {k : ℕ} (rows : List (Row k)) (term : ℕ × ℤ) : Row k :=
  let (a,b) := selected rows term.1
  ((fun v => term.2 * a v), term.2 * b)

def combined {k : ℕ} (rows : List (Row k)) (terms : List (ℕ × ℤ)) : Row k :=
  ((fun v => (terms.map fun term => (scaled rows term).1 v).sum),
   (terms.map fun term => (scaled rows term).2).sum)

def valid {k : ℕ} (rows : List (Row k)) (den : ℤ) (terms : List (ℕ × ℤ)) : Bool :=
  let (a,b) := combined rows terms
  decide (0 < den) && terms.all (fun term => decide (term.2 ≤ 0)) &&
    (none :: (pairs k).map some).all (fun v => decide (a v ≤ den * objective k v)) &&
    decide (3 * den ≤ k * den + b)

@[simp] theorem evaluate_zero {k : ℕ} (z : Point k) : evaluate 0 z = 0 := by
  simp [evaluate]

@[simp] theorem evaluate_add {k : ℕ} (a b : Coeff k) (z : Point k) :
    evaluate (a + b) z = evaluate a z + evaluate b z := by
  simp [evaluate, add_mul, Finset.sum_add_distrib]

@[simp] theorem evaluate_smul {k : ℕ} (d : ℤ) (a : Coeff k) (z : Point k) :
    evaluate (d • a) z = (d : ℝ) * evaluate a z := by
  simp [evaluate, Finset.mul_sum, smul_eq_mul, mul_assoc, mul_add]

@[simp] theorem evaluate_unit {k : ℕ} (v : Var k) (z : Point k) :
    evaluate (unit v) z = z v := by
  simp [evaluate, unit, apply_ite (fun a : ℤ => (a : ℝ)), ite_mul]

@[simp] theorem evaluate_sum {k : ℕ} {I : Type*} (s : Finset I)
    (a : I → Coeff k) (z : Point k) :
    evaluate (∑ i ∈ s, a i) z = ∑ i ∈ s, evaluate (a i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert, hi, ih]

@[simp] theorem evaluate_neg {k : ℕ} (a : Coeff k) (z : Point k) :
    evaluate (-a) z = -evaluate a z := by
  simp [evaluate, Finset.sum_neg_distrib]

@[simp] theorem evaluate_sub {k : ℕ} (a b : Coeff k) (z : Point k) :
    evaluate (a - b) z = evaluate a z - evaluate b z := by
  simp [sub_eq_add_neg]

theorem combined_sound {k : ℕ} (rows : List (Row k)) (terms : List (ℕ × ℤ))
    (z : Point k) (hr : ∀ r ∈ rows, evaluate r.1 z ≤ r.2)
    (ht : ∀ term ∈ terms, term.2 ≤ 0) :
    ((combined rows terms).2 : ℝ) ≤ evaluate (combined rows terms).1 z := by
  induction terms with
  | nil => simp [combined, evaluate]
  | cons hd tl ih =>
    have hrow : evaluate (selected rows hd.1).1 z ≤ (selected rows hd.1).2 := by
      unfold selected
      cases h : rows[hd.1]? with
      | none => simp
      | some r => exact hr r (List.mem_of_getElem? h)
    have hm := mul_le_mul_of_nonpos_left hrow (show (hd.2 : ℝ) ≤ 0 by
      exact_mod_cast ht hd (by simp))
    have hb := ih (fun term h => ht term (List.mem_cons_of_mem hd h))
    have hsplit : (combined rows (hd :: tl)).1 =
        hd.2 • (selected rows hd.1).1 + (combined rows tl).1 := by
      funext v
      simp [combined, scaled, smul_eq_mul]
    have hsplit' : (combined rows (hd :: tl)).2 =
        hd.2 * (selected rows hd.1).2 + (combined rows tl).2 := rfl
    rw [hsplit, hsplit', evaluate_add, evaluate_smul, Int.cast_add, Int.cast_mul]
    exact add_le_add hm hb

theorem certificate_sound {k : ℕ} (rows : List (Row k)) (den : ℤ) (terms : List (ℕ × ℤ))
    (hc : valid rows den terms = true) (z : Point k) (hz : ∀ v, 0 ≤ z v)
    (hr : ∀ r ∈ rows, evaluate r.1 z ≤ r.2) :
    3 ≤ (k : ℝ) + evaluate (objective k) z := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨hd, ht⟩, ha⟩, hb⟩ := hc
  have h1 := combined_sound rows terms z hr ht
  have ha' (v : Var k) : (combined rows terms).1 v ≤ den * objective k v := by
    apply ha
    rcases v with (_ | ⟨i,j⟩)
    · simp
    · simp [pairs]
  have h2 : evaluate (combined rows terms).1 z ≤ (den : ℝ) * evaluate (objective k) z := by
    rw [← evaluate_smul]
    apply Finset.sum_le_sum
    intro v _
    apply mul_le_mul_of_nonneg_right _ (hz v)
    simpa [smul_eq_mul] using (show ((combined rows terms).1 v : ℝ) ≤
      ((den * objective k v : ℤ) : ℝ) by exact_mod_cast ha' v)
  have h3 : 3 * (den : ℝ) ≤ k * (den : ℝ) + (combined rows terms).2 := by
    exact_mod_cast hb
  have hd' : (0 : ℝ) < den := by exact_mod_cast hd
  exact le_of_mul_le_mul_left (by nlinarith [h1.trans h2]) hd'

end FractionalDeficit.Local
