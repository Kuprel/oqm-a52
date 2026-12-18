import A52.Registers

/-! These fixed arithmetic programs produce the next grid point and the four
run lengths in a rotation. All bounds cover *every* possible input count. -/
namespace A52.Plan

open scoped A52.Counter
open Counter (Run Expr allowance expr_cost)
open Counter.Expr (reg bin fits leaves)
variable {m : ℕ} (p : Plan m)

def updateExpr (r v k : ℕ) : Expr :=
  let c := reg p.N *ᵤ reg r
  let hi := reg 2 *ᵤ reg p.D
  let u := bin .cap hi (reg v) *ᵤ c +ᵤ reg 2 *ᵤ reg k *ᵤ reg p.K *ᵤ reg p.D
  let z := reg p.N *ᵤ reg p.K *ᵤ reg p.D
  bin .cap hi ((u -ᵤ z) /ᵤ c)

theorem update_out (j v k : ℕ) :
    (p.updateExpr (reps p.K j) v k).run.out = p.next j v k := by
  rw [Expr.run_val]
  rfl

theorem update_cost (n : ℕ) {r v k : ℕ} (hr : r ≤ p.R) (hv : v ≤ 2*p.D) (hk : k ≤ p.N) :
    (p.updateExpr r v k).run.steps ≤ allowance (p.limit n) := by
  apply expr_cost
  · simp [updateExpr, fits, limit]
    omega
  · simp [updateExpr, leaves]

def phaseExpr (long : Bool) (v : ℕ) (positive unit : Bool) : Expr :=
  let u := if positive then reg p.D else bin .cap (reg 2 *ᵤ reg p.D) (reg v)
  let z := if unit then p.coeffs.1 else p.coeffs.2
  let a := reg 2 *ᵤ reg p.coeffs.1 *ᵤ (reg (p.num long) *ᵤ u)
  let b := reg (p.den long) *ᵤ reg p.D *ᵤ reg p.q
  (a /ᵤ b) *ᵤ reg z

theorem phase_out (long : Bool) (v : ℕ) (pos unit : Bool) :
    (p.phaseExpr long v pos unit).run.out =
      (p.countPhase long (if pos then p.D else p.cap v)) *
        (if unit then p.coeffs.1 else p.coeffs.2) := by
  rw [Expr.run_val]
  cases pos <;> rfl

theorem phase_cost (n : ℕ) (long : Bool) {v : ℕ} (hv : v ≤ 2*p.D) (pos unit : Bool) :
    (p.phaseExpr long v pos unit).run.steps ≤ allowance (p.limit n) := by
  have ha := p.coeffs_spec.small
  have hb := p.coeffs_spec.order
  have hc := p.num_bound long
  have hd : p.den long ≤ p.K := by cases long; exact le_rfl; exact p.K_pos
  apply expr_cost
  · cases pos <;> cases unit <;> simp [phaseExpr, fits, limit] <;> omega
  · cases pos <;> simp [phaseExpr, leaves]

/-- Emit four constant runs in matrix order. The emission charge includes the
end test of each run, one pop and one emitted token per mark. -/
def emitPhases (long : Bool) (v : ℕ) : Run (List Phase) :=
  let a := (p.phaseExpr long v true true).run
  let b := (p.phaseExpr long v true false).run
  let c := (p.phaseExpr long v false true).run
  let d := (p.phaseExpr long v false false).run
  let l := List.replicate a.out Phase.one ++ List.replicate b.out Phase.negRoot ++
    List.replicate c.out Phase.negOne ++ List.replicate d.out Phase.root
  ⟨l,a.steps+b.steps+c.steps+d.steps + (2*l.length+8)⟩

@[simp] theorem emit_out (long : Bool) (v : ℕ) :
    (p.emitPhases long v).out = p.phases long v := by
  simp only [emitPhases, phase_out, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem phases_le (n : ℕ) (long : Bool) (v : ℕ) :
    (p.phases long v).length ≤ p.rotationSize n := by
  have h := p.rotation_le (n := n) (fun _ => 0) long v
  rw [rotation_len] at h
  omega

theorem emit_cost (n : ℕ) (long : Bool) {v : ℕ} (hv : v ≤ 2*p.D) :
    (p.emitPhases long v).steps ≤
      4*allowance (p.limit n) + (2*p.rotationSize n+8) := by
  have hl := p.phases_le n long v
  rw [← emit_out] at hl
  have ha := p.phase_cost n long hv true true
  have hb := p.phase_cost n long hv true false
  have hc := p.phase_cost n long hv false true
  have hd := p.phase_cost n long hv false false
  simp only [emitPhases] at hl ⊢
  omega

/-- The result array is filled from left to right. The old array is read-only
throughout. Each output word is copied once. -/
def updateRun (r : ℕ) (v k : Counts m) : Run (Counts m) :=
  let f := fun i => (p.updateExpr r (v i) (k i)).run
  ⟨fun i => (f i).out, ∑ i, ((f i).steps + 2*(f i).out + 3)⟩

theorem updateRun_out (j : ℕ) (v k : Counts m) :
    (p.updateRun (reps p.K j) v k).out = p.move j v k := by
  simp only [updateRun, update_out]
  rfl

theorem updateRun_cost (n : ℕ) {j : ℕ} (hj : j ≤ p.s) {v k : Counts m}
    (hv : ∀ i, v i ≤ 2*p.D) (hk : ∀ i, k i ≤ p.N) :
    (p.updateRun (reps p.K j) v k).steps ≤ m * (allowance (p.limit n)+2*(2*p.D)+3) := by
  simp only [updateRun]
  calc
    _ ≤ ∑ _ : Fin m, (allowance (p.limit n)+2*(2*p.D)+3) := by
      apply Finset.sum_le_sum
      intro i _
      rw [update_out]
      exact Nat.add_le_add (Nat.add_le_add (p.update_cost n (p.reps_bound hj) (hv i) (hk i))
        (Nat.mul_le_mul_left 2 (p.next_le j (v i) (k i)))) le_rfl
    _ = _ := by simp

end A52.Plan
