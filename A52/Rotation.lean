import A52.Wires

/-! A scratch qubit extracts the ±1 eigenspaces of a Pauli string.
A one-qubit diagonal phase, followed by uncomputation, rotates the data.
The proof acts on arbitrary amplitude columns, including entangled inputs. -/
noncomputable section
namespace A52

open Complex
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- If the columns of M are λ-eigenvectors (or zero), exponentiation acts by exp λ. -/
theorem exp_columns (X M : Op ι) (z : ℂ) (h : X * M = z • M) :
    NormedSpace.exp X * M = Complex.exp z • M := by
  let +nondep : NormedAlgebra ℚ (Op ι) := .restrictScalars ℚ ℂ _
  have hs : SemiconjBy M (algebraMap ℂ (Op ι) z) X := by
    rw [SemiconjBy, h, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
  have he := hs.exp_right
  rw [SemiconjBy, ← NormedSpace.map_exp (algebraMap ℂ (Op ι)) (continuous_algebraMap _ _),
    Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one] at he
  rw [Complex.exp_eq_exp_ℂ]
  exact he.symm

def rootHalf : ℂ := (Real.sqrt (1/2) : ℝ)

theorem rootHalf_mul : rootHalf * rootHalf = 1/2 := by
  rw [rootHalf, ← sq, ← ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Each component is the amplitude in the corresponding ancilla sector. -/
def hadamard (v : Op ι × Op ι) : Op ι × Op ι :=
  (rootHalf • (v.1 + v.2), rootHalf • (v.1 - v.2))

def zPhase (s : ℝ) (v : Op ι × Op ι) : Op ι × Op ι :=
  (Complex.exp (s * -I) • v.1, Complex.exp (s * I) • v.2)

omit [Fintype ι] [DecidableEq ι] in
theorem phase_add (s t : ℝ) (v : Op ι × Op ι) :
    zPhase s (zPhase t v) = zPhase (s+t) v := by
  simp only [zPhase, ofReal_add, add_mul, Complex.exp_add, smul_smul]

def splitOp (S : Op ι) (v : Op ι × Op ι) : Op ι × Op ι :=
  let u := hadamard v
  hadamard (u.1, S * u.2)

theorem split_formula (S A B : Op ι) : splitOp S (A,B) =
    ((1/2:ℂ) • (A+B+S*(A-B)), (1/2:ℂ) • (A+B-S*(A-B))) := by
  simp only [splitOp, hadamard, mul_smul_comm, ← smul_add, ← smul_sub, smul_smul,
    rootHalf_mul]

theorem combine (S A B : Op ι) (hA : S*A = A) (hB : S*B = -B) :
    splitOp S (A,B) = (A+B,0) := by
  rw [split_formula, mul_sub, hA, hB, sub_neg_eq_add, sub_self, smul_zero,
    ← two_smul ℂ (A+B), smul_smul, one_div, inv_mul_cancel₀ (by norm_num : (2:ℂ) ≠ 0),
    one_smul]

theorem phase_rotation (S : Op ι) (hS : S*S = 1) (s : ℝ) (A : Op ι) :
    splitOp S (zPhase s (splitOp S (A,0))) = (run ((-I) • S) s * A, 0) := by
  let P := (1/2:ℂ) • (A+S*A)
  let Q := (1/2:ℂ) • (A-S*A)
  have hP : S*P = P := by
    unfold P
    rw [mul_smul_comm, mul_add, ← mul_assoc, hS, one_mul, add_comm]
  have hQ : S*Q = -Q := by
    unfold Q
    rw [mul_smul_comm, mul_sub, ← mul_assoc, hS, one_mul, ← smul_neg, neg_sub]
  have hsum : P+Q = A := by
    unfold P Q
    rw [← smul_add, show A + S*A + (A - S*A) = A+A by abel, ← two_smul ℂ, smul_smul]
    norm_num
  have hsplit : splitOp S (A,0) = (P,Q) := by
    rw [split_formula, add_zero, sub_zero]
  have h1 : run ((-I) • S) s * P = Complex.exp (s * -I) • P := by
    apply exp_columns
    rw [smul_mul_assoc, smul_mul_assoc, hP, ← Complex.coe_smul, smul_smul]
  have h2 : run ((-I) • S) s * Q = Complex.exp (s * I) • Q := by
    apply exp_columns
    rw [smul_mul_assoc, smul_mul_assoc, hQ, smul_neg, neg_smul, neg_neg,
      ← Complex.coe_smul, smul_smul]
  rw [hsplit, zPhase, combine S _ _ (by rw [mul_smul_comm, hP])
    (by rw [mul_smul_comm, hQ, smul_neg]), ← h1, ← h2, ← mul_add, hsum]

variable {n : ℕ}

def onWire : Gate n → Mat n × Mat n → Mat n × Mat n
  | .had, v => hadamard v
  | .ctrl i a, v => (v.1, wire n i a * v.2)
  | .phase a, v => zPhase (angle a) v

def execute (l : List (Gate n)) (v : Mat n × Mat n) := l.foldr onWire v

theorem execute_append (l r : List (Gate n)) (v : Mat n × Mat n) :
    execute (l ++ r) v = execute l (execute r v) := List.foldr_append

theorem execute_ctrl (l : List (Fin n × Fin 4)) (v : Mat n × Mat n) :
    execute (l.map fun e => Gate.ctrl e.1 e.2) v =
      (v.1, (l.map fun e => wire n e.1 e.2).prod * v.2) := by
  induction l with
  | nil => simp [execute]
  | cons e l ih =>
    simp only [execute, List.map_cons, List.foldr_cons, onWire, List.prod_cons, mul_assoc] at *
    rw [ih]

theorem execute_split (w : Word n) (v : Mat n × Mat n) :
    execute (splitWire w) v = splitOp (string w) v := by
  rw [splitWire, execute_append, execute_append, execute_ctrl, wire_prod]
  rfl

theorem execute_phase (l : List Phase) (v : Mat n × Mat n) :
    execute (l.map Gate.phase) v = zPhase (l.map angle).sum v := by
  induction l with
  | nil => simp [execute, zPhase]
  | cons a l ih =>
    simp only [execute, List.map_cons, List.foldr_cons, onWire, List.sum_cons] at *
    rw [ih, phase_add]

/-- The scratch wire returns to |0⟩ exactly. No controlled unknown call is used. -/
theorem rotation_correct (w : Word n) (l : List Phase) (A : Mat n) :
    execute (rotation w l) (A,0) = (run ((-I) • string w) (l.map angle).sum * A, 0) := by
  rw [rotation, execute_append, execute_append, execute_split, execute_phase, execute_split]
  exact phase_rotation _ (string_sq w) _ A

end A52
