import A52.Rotation

/-! Bell preparation and a swap made from individual two-wire exchanges.
In the readout each exchange is controlled by the test ancilla (Fredkin). -/
noncomputable section
namespace A52
open Matrix Complex
open scoped Kronecker

/-- In scaled two-qubit amplitudes, |00⟩ has entry √2.
The first wire gets H, then controls an X on the second. -/
def zeroPair : Op (Fin 2) := !![(Real.sqrt 2 : ℝ),0;0,0]
def localH : Op (Fin 2) := !![rootHalf, rootHalf; rootHalf, -rootHalf]
def cnot (A : Op (Fin 2)) : Op (Fin 2) :=
  Matrix.of fun i j => A i (j + i)

def bell : Op (Fin 2) := cnot (localH * zeroPair)

theorem bell_eq : bell = 1 := by
  have h : rootHalf * (Real.sqrt 2 : ℂ) = 1 := by
    rw [rootHalf, ← ofReal_mul, ← Real.sqrt_mul (by norm_num)]
    norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [bell, cnot, localH, zeroPair, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply, h, show (1:Fin 2)+1 = 0 by decide]

/-- n independent Bell pairs. Rows index system wires and columns index references. -/
def prepare : (n : ℕ) → Mat n
  | 0 => 1
  | n+1 => bell ⊗ₖ prepare n

@[simp] theorem prepare_eq (n : ℕ) : prepare n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prepare, bell_eq, ih]
    exact one_kronecker_one (m := Fin 2) (n := Space n)

abbrev Two (n : ℕ) := Space n × Space n
abbrev Both (n : ℕ) := Op (Two n)

/-- Swap a single coordinate between two registers. -/
def exchange : (n : ℕ) → Fin n → Two n → Two n
  | 0, i, _ => Fin.elim0 i
  | n+1, i, v => Fin.cases (motive := fun _ => Two (n+1))
      ((v.2.1,v.1.2),(v.1.1,v.2.2))
      (fun k =>
        let u := exchange n k (v.1.2,v.2.2)
        ((v.1.1,u.1),(v.2.1,u.2))) i

variable {n : ℕ}

theorem exchange_tail (l : List (Fin n)) (a b : Fin 2) (v : Two n) :
    (l.map Fin.succ).foldl (fun u i => exchange (n+1) i u) ((a,v.1),(b,v.2)) =
      let z := l.foldl (fun u i => exchange n i u) v
      ((a,z.1),(b,z.2)) := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, List.foldl_cons, List.foldl_cons]
    exact ih (exchange n i v)

theorem exchange_all (v : Two n) :
    (List.finRange n).foldl (fun u i => exchange n i u) v = v.swap := by
  induction n with
  | zero => exact Subsingleton.elim (α := Unit × Unit) _ _
  | succ n ih =>
    rw [List.finRange_succ, List.foldl_cons]
    have h := exchange_tail (List.finRange n) v.2.1 v.1.1 (v.1.2,v.2.2)
    rw [ih] at h
    exact h

/-- One Fredkin on the two output wires, then one on the two reference wires.
Only the ancilla-one sector is changed. -/
def swapSite (i : Fin n) (A : Both n) : Both n :=
  let row := A.submatrix (exchange n i) id
  row.submatrix id (exchange n i)

theorem swap_sites (l : List (Fin n)) (A : Both n) (u v : Two n) :
    (l.foldr swapSite A) u v =
      A (l.foldl (fun z i => exchange n i z) u) (l.foldl (fun z i => exchange n i z) v) := by
  induction l generalizing u v with
  | nil => rfl
  | cons i l ih => exact ih _ _

theorem swap_choi (A B : Mat n) :
    (List.finRange n).foldr swapSite (B ⊗ₖ A) = A ⊗ₖ B := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rw [swap_sites, exchange_all, exchange_all]
  exact mul_comm _ _

end A52
