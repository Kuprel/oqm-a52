import A52.Swap
import A52.Probe

/-! Execute the readout on two prepared arms. The sign law is derived from
the zero sector of the final test qubit. -/
namespace A52
variable {n : ℕ}

inductive TestGate (n : ℕ) where
  | had
  | s
  | row (i : Fin n)
  | col (i : Fin n)
  | ctrl (i : Fin n) (label : Fin 4)
  deriving Repr, DecidableEq

def fredkins (l : List (Fin n)) : List (TestGate n) :=
  l.flatMap fun i => [.col i, .row i]

def testCode (w : Word n) : List (TestGate n) :=
  [.had, .s] ++ ((sites w).map fun e => .ctrl e.1 e.2) ++
    fredkins (List.finRange n) ++ [.had]

theorem test_length (w : Word n) : (testCode w).length = 3*n+3 := by
  simp [testCode, sites, fredkins, List.length_flatMap, List.map_const', List.sum_replicate]
  omega

noncomputable section
open Matrix Complex
open scoped Kronecker Matrix.Norms.L2Operator

def testAction : TestGate n → Both n × Both n → Both n × Both n
  | .had, v => hadamard v
  | .s, v => (v.1, I • v.2)
  | .row i, v => (v.1, v.2.submatrix (exchange n i) id)
  | .col i, v => (v.1, v.2.submatrix id (exchange n i))
  | .ctrl i a, v => (v.1, (wire n i a ⊗ₖ (1 : Mat n)) * v.2)

def testPlay (l : List (TestGate n)) (v : Both n × Both n) := l.foldr testAction v

theorem test_append (l r : List (TestGate n)) (v : Both n × Both n) :
    testPlay (l ++ r) v = testPlay l (testPlay r v) := List.foldr_append

theorem test_swaps (l : List (Fin n)) (a : ℂ) (X Y : Both n) :
    testPlay (fredkins l) (X, a • Y) = (X, a • (l.foldr swapSite Y)) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [fredkins, List.flatMap_cons, test_append]
    unfold fredkins at ih
    rw [ih]
    rfl

theorem test_controls (l : List (Fin n × Fin 4)) (a : ℂ) (X : Both n) (A B : Mat n) :
    testPlay (l.map fun e => TestGate.ctrl e.1 e.2) (X, a • (A ⊗ₖ B)) =
      (X, a • ((((l.map fun e => wire n e.1 e.2).prod) * A) ⊗ₖ B)) := by
  induction l with
  | nil => simp [testPlay]
  | cons i l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, mul_assoc]
    unfold testPlay at *
    rw [List.foldr_cons, ih, testAction]
    simp only [mul_smul_comm, ← mul_kronecker_mul, one_mul]

/-- Both amplitudes of the final test qubit, including the phase from S. -/
theorem test_branches (w : Word n) (A B : Mat n) :
    testPlay (testCode w) (B ⊗ₖ A,0) =
      ((1/2:ℂ) • ((B ⊗ₖ A) + ((star ((-I) • string w) * A) ⊗ₖ B)),
       (1/2:ℂ) • ((B ⊗ₖ A) - ((star ((-I) • string w) * A) ⊗ₖ B))) := by
  have h0 : testPlay [.had] (B ⊗ₖ A,0) =
      (rootHalf • (B ⊗ₖ A), rootHalf • (B ⊗ₖ A)) := by
    simp [testPlay, testAction, hadamard]
  rw [testCode, test_append, test_append, test_append, h0, test_swaps, swap_choi,
    test_controls, wire_prod, star_smul, string_star, show star (-I) = I by simp,
    smul_mul_assoc, smul_kronecker]
  simp only [testPlay, List.foldr_cons, List.foldr_nil, testAction, hadamard]
  rw [smul_comm I rootHalf, ← smul_add, ← smul_sub, smul_smul, smul_smul, rootHalf_mul]

/-- Born probability in the scaled Choi amplitude convention. -/
def zeroProb (u : Both n × Both n) := (tr (star u.1 * u.1)).re

def oneProb (u : Both n × Both n) := (tr (star u.2 * u.2)).re

def testMean (w : Word n) (A B : Mat n) : ℝ :=
  2 * zeroProb (testPlay (testCode w) (B ⊗ₖ A,0)) - 1

theorem zero_prob_eq (w : Word n) (A B : Mat n) :
    zeroProb (testPlay (testCode w) (B ⊗ₖ A,0)) =
      plusProb (B ⊗ₖ A) ((star ((-I) • string w) * A) ⊗ₖ B) := by
  simp only [zeroProb, test_branches]
  rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,
    Complex.coe_smul, star_smul, star_trivial, smul_mul_assoc, mul_smul_comm, smul_smul,
    tr_smul, Complex.smul_re, smul_eq_mul, plusProb]
  ring

theorem one_prob_eq (w : Word n) (A B : Mat n) :
    oneProb (testPlay (testCode w) (B ⊗ₖ A,0)) =
      plusProb (B ⊗ₖ A) (-((star ((-I) • string w) * A) ⊗ₖ B)) := by
  simp only [oneProb, test_branches]
  rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,
    Complex.coe_smul, star_smul, star_trivial, smul_mul_assoc, mul_smul_comm, smul_smul,
    tr_smul, Complex.smul_re, smul_eq_mul, plusProb, sub_eq_add_neg]
  ring

theorem control_unit (w : Word n) : (-I) • string w ∈ unitary (Mat n) := by
  rw [Unitary.mem_iff, star_smul, string_star]
  constructor <;> rw [smul_mul_assoc, mul_smul_comm, smul_smul, string_sq] <;> simp

theorem test_normalized (w : Word n) {A B : Mat n} (ha : A ∈ unitary (Mat n))
    (hb : B ∈ unitary (Mat n)) :
    let u := testPlay (testCode w) (B ⊗ₖ A,0)
    zeroProb u + oneProb u = 1 := by
  have hy := tensor_unit ((unitary _).mul_mem (Unitary.star_mem (control_unit w)) ha) hb
  have hn : -((star ((-I) • string w) * A) ⊗ₖ B) ∈ unitary (Both n) := by
    simpa [Unitary.mem_iff] using hy
  dsimp only
  rw [zero_prob_eq, one_prob_eq, plus_formula _ _ (tensor_unit hb ha) hy,
    plus_formula _ _ (tensor_unit hb ha) hn, mul_neg]
  simp only [tr, Matrix.trace_neg, neg_div, Complex.neg_re]
  ring

theorem test_mean_eq (w : Word n) {A B : Mat n} (ha : A ∈ unitary (Mat n))
    (hb : B ∈ unitary (Mat n)) :
    testMean w A B = read ((-I) • string w) A B := by
  rw [testMean, zero_prob_eq, born _ _ _ (control_unit w) ha hb]
  ring

end
end A52
