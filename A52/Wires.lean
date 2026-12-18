import A52.Pauli
import A52.Pulses

/-! The input format is two bits per site. Site 0 is the leftmost tensor factor.
Products and gate lists use the same order, rightmost first. -/
namespace A52

abbrev Word (n : ℕ) := Fin n → Fin 4

inductive Phase where
  | one | negOne | root | negRoot
  deriving DecidableEq, Repr

/-- All discrete gates in one compensation block. Each has at most two wires.
The scratch wire is implicit in all three constructors. -/
inductive Gate (n : ℕ) where
  | had
  | ctrl (i : Fin n) (label : Fin 4)
  | phase (a : Phase)
  deriving DecidableEq, Repr

/-- A signed number of copies of a-b√2, encoded by a pair of counts. -/
def pulseWord (p : ℕ × ℕ) (pos neg : ℕ) : List Phase :=
  List.replicate (pos*p.1) .one ++ List.replicate (pos*p.2) .negRoot ++
  List.replicate (neg*p.1) .negOne ++ List.replicate (neg*p.2) .root

variable {n : ℕ}

def sites (w : Word n) : List (Fin n × Fin 4) := List.ofFn fun i => (i,w i)

def splitWire (w : Word n) : List (Gate n) :=
  [.had] ++ ((sites w).map fun e => .ctrl e.1 e.2) ++ [.had]

def rotation (w : Word n) (l : List Phase) : List (Gate n) :=
  splitWire w ++ l.map Gate.phase ++ splitWire w

theorem rotation_len (w : Word n) (l : List Phase) :
    (rotation w l).length = 2*(n+2) + l.length := by
  simp [rotation, splitWire, sites]
  omega

theorem pulse_len (p : ℕ × ℕ) (a b : ℕ) :
    (pulseWord p a b).length = (a+b)*(p.1+p.2) := by
  simp [pulseWord]
  ring

noncomputable section
open Matrix Complex
open scoped Kronecker Matrix.Norms.L2Operator

abbrev Space (n : ℕ) := (register n).H
abbrev Mat (n : ℕ) := Op (Space n)

/-- Convert the input bits to the tensor label used in the original theorem. -/
def pack : {n : ℕ} → Word n → (register n).W
  | 0, _ => ()
  | n+1, w => (w 0, pack (n := n) (fun i => w i.succ))

def unpack : {n : ℕ} → (register n).W → Word n
  | 0, _ => Fin.elim0
  | n+1, w => Fin.cases w.1 (unpack (n := n) w.2)

@[simp] theorem pack_unpack (w : (register n).W) : pack (unpack w) = w := by
  induction n with
  | zero => exact Subsingleton.elim (α := Unit) _ _
  | succ n ih =>
    change (unpack w 0, pack (fun i : Fin n => unpack w i.succ)) = _
    rw [unpack]
    change (w.1, pack (unpack (n := n) w.2)) = _
    rw [ih]
    rfl

def wire : (n : ℕ) → Fin n → Fin 4 → Mat n
  | 0, i, _ => Fin.elim0 i
  | n+1, i, a => Fin.cases
    (motive := fun _ => Op (Fin 2 × Space n))
    (spin a ⊗ₖ (1 : Mat n))
    (fun j => (1 : Op (Fin 2)) ⊗ₖ wire n j a) i

def string (w : Word n) : Mat n := (register n).P (pack w)

theorem string_sq (w : Word n) : string w * string w = 1 :=
  (register n).square _

theorem string_star (w : Word n) : star (string w) = string w :=
  (register n).herm _

theorem lift_prod (l : List (Mat n)) :
    (l.map fun A => (1 : Op (Fin 2)) ⊗ₖ A).prod = (1 : Op (Fin 2)) ⊗ₖ l.prod := by
  induction l with
  | nil => exact one_kronecker_one.symm
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, List.prod_cons, ih, ← mul_kronecker_mul, one_mul]

/-- A common control and n one-site operations implement the entire word. -/
theorem wire_prod (w : Word n) :
    ((sites w).map fun e => wire n e.1 e.2).prod = string w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let v : Word n := fun i => w i.succ
    have h := lift_prod ((sites v).map fun e => wire n e.1 e.2)
    rw [ih] at h
    simp only [sites, List.map_ofFn, Function.comp_def] at h ⊢
    rw [List.ofFn_succ, List.prod_cons]
    simp only [wire, Fin.cases_zero, Fin.cases_succ]
    change (spin (w 0) ⊗ₖ (1 : Mat n)) *
      (List.ofFn fun i : Fin n => (1 : Op (Fin 2)) ⊗ₖ wire n i (v i)).prod =
      spin (w 0) ⊗ₖ string v
    rw [h, ← mul_kronecker_mul, mul_one, one_mul]

def angle : Phase → ℝ
  | .one => 1
  | .negOne => -1
  | .root => Real.sqrt 2
  | .negRoot => -Real.sqrt 2

theorem pulse_angle (p : ℕ × ℕ) (a b : ℕ) :
    ((pulseWord p a b).map angle).sum = ((a:ℝ)-b) * delta p := by
  simp [pulseWord, List.map_replicate, List.sum_replicate, angle, delta, nsmul_eq_mul]
  ring

end
end A52
