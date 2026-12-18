import A52.Plan
import A52.Rotation
import A52.Product

/-! A compiler from a vector of bounded counts and a table of Pauli words to
actual gates. The controller sees only integers, bits and previous outcomes. -/
namespace A52
variable {n m : ℕ}

abbrev Table (n m : ℕ) := Fin m → Word n
abbrev Counts (m : ℕ) := Fin m → ℕ

def repeatList {α : Type} (r : ℕ) (l : List α) := (List.replicate r l).flatten

@[simp] theorem repeat_length {α : Type} (r : ℕ) (l : List α) :
    (repeatList r l).length = r * l.length := by
  induction r with
  | zero => simp [repeatList]
  | succ r ih =>
    unfold repeatList at *
    rw [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.succ_mul, add_comm]

namespace Plan
variable (p : Plan m)

def countPhase (long : Bool) (u : ℕ) :=
  ticks p.coeffs (p.num long * u) (p.den long * p.D * p.q)

def phases (long : Bool) (v : ℕ) : List Phase :=
  pulseWord p.coeffs (p.countPhase long p.D) (p.countPhase long (p.cap v))

def cycleGates (w : Table n m) (long : Bool) (v : Counts m) : List (Gate n) :=
  ((List.finRange m).map fun a => rotation (w a) (p.phases long (v a))).flatten

def compile (w : Table n m) (long : Bool) (v : Counts m) : List (Gate n) :=
  repeatList p.q (p.cycleGates w long v)

def rotationSize (n : ℕ) := 2*(n+2) + (8*(7*p.L))*(2*(7*p.L))

theorem countPhase_le (long : Bool) {u : ℕ} (hu : u ≤ 2*p.D) :
    p.countPhase long u ≤ 4*(7*p.L) := by
  have := p.den_pos long
  have := p.D_pos
  have := p.q_pos
  exact (ticks_le _ (by positivity) (p.ratio_bound long hu)).trans
    (Nat.mul_le_mul_left _ p.coeffs_spec.small)

theorem rotation_le (w : Word n) (long : Bool) (v : ℕ) :
    (rotation w (p.phases long v)).length ≤ p.rotationSize n := by
  have h1 := p.countPhase_le long (show p.D ≤ 2*p.D by omega)
  have h2 := p.countPhase_le long (show p.cap v ≤ 2*p.D by exact min_le_left _ _)
  have h3 := p.coeffs_spec.small
  have h4 := p.coeffs_spec.order
  rw [rotation_len, phases, pulse_len, rotationSize]
  exact Nat.add_le_add_left (Nat.mul_le_mul (by omega) (by omega)) _

theorem compile_le (w : Table n m) (long : Bool) (v : Counts m) :
    (p.compile w long v).length ≤ p.q * (m * p.rotationSize n) := by
  rw [compile, repeat_length]
  refine Nat.mul_le_mul_left _ ?_
  have aux (l : List (Fin m)) :
      ((l.map fun a => rotation (w a) (p.phases long (v a))).flatten).length ≤
      l.length * p.rotationSize n := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons, List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul,
        Nat.add_comm (_ * _)]
      exact Nat.add_le_add (p.rotation_le _ _ _) ih
  simpa only [cycleGates, List.length_finRange] using aux (List.finRange m)

noncomputable section
open Complex
open scoped Matrix.Norms.L2Operator

def realized (long : Bool) (v : ℕ) : ℝ := ((p.phases long v).map angle).sum
def factor (w : Table n m) (long : Bool) (v : Counts m) (a : Fin m) : Mat n :=
  run ((-I) • string (w a)) (p.realized long (v a))

def block (w : Table n m) (long : Bool) (v : Counts m) : Mat n :=
  ((List.finRange m).map (p.factor w long v)).prod ^ p.q

theorem denom_pos (long : Bool) : 0 < p.den long * p.D * p.q :=
  Nat.mul_pos (Nat.mul_pos (p.den_pos long) p.D_pos) p.q_pos

theorem countPhase_error (long : Bool) {u : ℕ} (hu : u ≤ 2*p.D) :
    |p.countPhase long u * delta p.coeffs -
      p.time long / p.q * (u/p.D:ℝ)| ≤ 3/p.L := by
  have h := ticks_error p.L_pos p.coeffs_spec (p.denom_pos long) (p.ratio_bound long hu)
  rw [show p.time long / p.q * (u/p.D:ℝ) =
    ((p.num long * u:ℕ):ℝ) / ((p.den long * p.D * p.q:ℕ):ℝ) by
      rw [time]
      push_cast
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring]
  exact h

theorem angle_error (long : Bool) (v : ℕ) :
    |p.realized long v - p.time long / p.q * (-p.value v)| ≤ 6/p.L := by
  have h1 := p.countPhase_error long (show p.D ≤ 2*p.D by omega)
  have h2 := p.countPhase_error long (show p.cap v ≤ 2*p.D by exact min_le_left _ _)
  rw [abs_le] at h1 h2
  rw [realized, phases, pulse_angle, value, sub_div, abs_le,
    show (6:ℝ)/p.L = 3/p.L + 3/p.L by ring]
  constructor <;> linarith

theorem cycle_correct (w : Table n m) (long : Bool) (v : Counts m) (A : Mat n) :
    execute (p.cycleGates w long v) (A,0) =
      (((List.finRange m).map (p.factor w long v)).prod * A, 0) := by
  unfold cycleGates
  induction List.finRange m with
  | nil => simp [execute]
  | cons i l ih =>
    rw [List.map_cons, List.flatten_cons, execute_append, ih, rotation_correct,
      List.map_cons, List.prod_cons, mul_assoc]
    rfl

/-- Executing the finite gate list gives the product matrix and a clean scratch wire. -/
theorem compile_correct (w : Table n m) (long : Bool) (v : Counts m) (A : Mat n) :
    execute (p.compile w long v) (A,0) = (p.block w long v * A,0) := by
  unfold compile block repeatList
  induction p.q with
  | zero => simp [execute]
  | succ j ih =>
    rw [List.replicate_succ, List.flatten_cons, execute_append, ih, cycle_correct, pow_succ',
      mul_assoc]

theorem block_unit (w : Table n m) (long : Bool) (v : Counts m) :
    p.block w long v ∈ unitary (Mat n) := by
  apply pow_mem
  apply prod_unit
  intro a
  apply run_unit
  rw [skewAdjoint.mem_iff, star_smul, string_star]
  simp

theorem block_error (w : Table n m) (long : Bool) (v : Counts m)
    (F : Labels (Space n) (Fin m)) (hw : ∀ a, F.P a = (-I) • string (w a)) :
    ‖p.block w long v - run (-(gen F (p.value ∘ v))) (p.time long)‖ ≤ 2/p.B := by
  let X : Fin m → Mat n := fun i => (-p.value (v i)) • F.P i
  have hx (i : Fin m) : X i ∈ skewAdjoint (Mat n) := by
    rw [skewAdjoint.mem_iff]
    simp only [X, star_smul, star_trivial, skewAdjoint.mem_iff.mp (F.skew i), smul_neg]
  have hb (i : Fin m) : ‖X i‖ ≤ 1 := by
    unfold X
    rw [norm_smul, Real.norm_eq_abs, abs_neg]
    exact (mul_le_of_le_one_right (abs_nonneg _) (F.bounded i)).trans (p.value_range _)
  have hu (i : Fin m) : p.factor w long v i ∈ unitary (Mat n) := by
    rw [factor, ← hw]
    exact run_unit (F.skew i) _
  have he (i : Fin m) : ‖p.factor w long v i - run (X i) (p.time long / p.q)‖ ≤ 6/p.L := by
    rw [factor, ← hw, show run (X i) (p.time long / p.q) =
      run (F.P i) (p.time long / p.q * -p.value (v i)) by rw [run, run]; unfold X; rw [smul_smul]]
    exact (run_change (F.skew _) (F.bounded _) _ _).trans (p.angle_error _ _)
  have h := product_bound X hx hb (List.finRange m) (p.time_range long).1 p.q_pos _ hu he
  have hs : ((List.finRange m).map X).sum = -(gen F (p.value ∘ v)) := by
    rw [List.finRange, List.map_ofFn, List.sum_ofFn]
    simp only [X, Function.comp_apply, neg_smul, Finset.sum_neg_distrib, gen]
  rw [hs, List.length_finRange] at h
  exact h.trans (p.block_budget long)

end
end Plan
end A52
