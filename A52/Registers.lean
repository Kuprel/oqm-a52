import A52.Arithmetic
import A52.Adaptive

/-! Arithmetic programs for the schedule. Inputs are the unary sizes n,m,T,s.
In particular the precision supplied to the controller is an integer stage
count, never an exact real. -/
namespace A52.Counter
open Expr

scoped infixl:65 " +ᵤ " => Expr.bin Op.plus
scoped infixl:65 " -ᵤ " => Expr.bin Op.minus
scoped infixl:70 " *ᵤ " => Expr.bin Op.times
scoped infixl:70 " /ᵤ " => Expr.bin Op.quot

def square (x : Expr) := x *ᵤ x

def doubleLoop : ℕ → Run ℕ
  | 0 => ⟨1,2⟩
  | i+1 =>
    let d := doubleLoop i
    let r := Stack.pushAll (Stack.encode d.out) (Stack.encode d.out)
    ⟨r.out.length,d.steps+r.steps+1⟩

@[simp] theorem double_out (i : ℕ) : (doubleLoop i).out = 2^i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [doubleLoop, Stack.push_eq, Stack.record, ih, add_eq]
    simp only [Stack.encode, List.length_replicate, pow_succ, Nat.mul_two]

theorem double_cost {i s : ℕ} (hi : i ≤ s) :
    (doubleLoop i).steps ≤ 2 + s*(2*2^s+2) := by
  apply le_trans (b := 2+i*(2*2^s+2)) _ (by gcongr)
  induction i with
  | zero => simp [doubleLoop]
  | succ i ih =>
    simp only [doubleLoop, Stack.push_eq, Stack.record, add_eq, double_out]
    rw [Nat.succ_mul i]
    have hp : 2^i ≤ 2^s := Nat.pow_le_pow_right (by decide) (by omega)
    have := ih (by omega)
    omega

def evalList (es : List Expr) : Run (List ℕ) :=
  ⟨es.map fun e => e.run.out, (es.map fun e => e.run.steps).sum⟩

theorem eval_cost (es : List Expr) {b : ℕ}
    (h : ∀ e ∈ es, e.fits b ∧ e.leaves ≤ 64) :
    (evalList es).steps ≤ es.length*allowance b := by
  induction es with
  | nil => simp [evalList]
  | cons a es ih =>
    have h1 := h a (by simp)
    have h2 := ih fun e he => h e (List.mem_cons_of_mem a he)
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (expr_cost _ h1.1 h1.2) h2

/-- Compile all size registers from inputs and the result of doubling. -/
def settings (m T s u : ℕ) : List Expr :=
  let k := reg 64 *ᵤ reg T *ᵤ square (reg m +ᵤ reg 1)
  let shots := reg 3 *ᵤ (reg m +ᵤ reg 1) *ᵤ (reg s +ᵤ reg 1) *ᵤ square (reg 8 *ᵤ square k)
  let r := reg 2 *ᵤ reg u
  let d := reg 8 *ᵤ reg u
  let b := reg 96 *ᵤ r *ᵤ square k
  let q := reg 2 *ᵤ b *ᵤ square (reg T *ᵤ (reg m +ᵤ reg 1))
  let l := reg 6 *ᵤ b *ᵤ q *ᵤ (reg m +ᵤ reg 1)
  [k,shots,r,d,b,q,l]

def pellBody (L : ℕ) (p : ℕ × ℕ) : Run (ℕ × ℕ) :=
  let test := (reg L -ᵤ reg p.1).run
  if test.out = 0 then ⟨p,test.steps+1⟩ else
    let a := (reg 3 *ᵤ reg p.1 +ᵤ reg 4 *ᵤ reg p.2).run
    let b := (reg 2 *ᵤ reg p.1 +ᵤ reg 3 *ᵤ reg p.2).run
    ⟨(a.out,b.out),test.steps+1+a.steps+b.steps⟩

def pellProgram (L : ℕ) : ℕ → Run (ℕ × ℕ)
  | 0 => ⟨(1,0),3⟩
  | i+1 =>
    let a := pellProgram L i
    let b := pellBody L a.out
    ⟨b.out,a.steps+b.steps+1⟩

@[simp] theorem pell_out (L i : ℕ) : (pellProgram L i).out = pell L i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [pellProgram, ih, pellBody, run_val, val, Op.result, Nat.sub_eq_zero_iff_le,
      pell, pellStep]
    split <;> split <;> first | rfl | omega

theorem pell_cost {L b : ℕ} (hl : 0 < L) (hb : 7*L ≤ b) (i : ℕ) :
    (pellProgram L i).steps ≤ 3 + i*(3*allowance b+2) := by
  induction i with
  | zero => simp [pellProgram]
  | succ i ih =>
    obtain ⟨_,ha,hc,_⟩ := pell_loop hl i
    let z := pell L i
    have h1 := expr_cost (reg L -ᵤ reg z.1) (B := b) (by simp [fits, z]; omega) (by simp [leaves])
    have h2 := expr_cost (reg 3 *ᵤ reg z.1 +ᵤ reg 4 *ᵤ reg z.2)
      (B := b) (by simp [fits, z]; omega) (by simp [leaves])
    have h3 := expr_cost (reg 2 *ᵤ reg z.1 +ᵤ reg 3 *ᵤ reg z.2)
      (B := b) (by simp [fits, z]; omega) (by simp [leaves])
    have hu : (pellBody L z).steps ≤ 3*allowance b+1 := by
      simp only [pellBody]
      split <;> simp only <;> omega
    unfold z at hu
    simp only [pellProgram, pell_out]
    rw [Nat.succ_mul i]
    omega

end A52.Counter

namespace A52.Plan
open Counter Counter.Expr
variable {m : ℕ} (p : Plan m)

/-- Common upper bound on every external register read by a formula. -/
def limit (n : ℕ) :=
  128 + n + m + p.T + p.s + p.K + p.N + p.R + 2*p.D + p.B + p.q + 7*p.L

def setup := evalList (settings m p.T p.s (doubleLoop p.s).out)

theorem setup_out : p.setup.out = [p.K,p.N,p.R,p.D,p.B,p.q,p.L] := by
  simp only [setup, evalList, settings, List.map_cons, List.map_nil, run_val, val, Op.result,
    square, double_out, K, N, R, D, B, q, L, scale, shots, sq]

theorem setup_cost (n : ℕ) : p.setup.steps ≤ 7*allowance (p.limit n) := by
  unfold setup
  rw [double_out]
  apply eval_cost
  have hu : 2^p.s ≤ p.R := Nat.le_mul_of_pos_left _ (by decide : 0 < 2)
  intro e he
  simp only [settings, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [fits, leaves, square, limit] <;> omega

def repeatProgram (j : ℕ) : Run ℕ :=
  let u := doubleLoop j
  let r := (reg u.out /ᵤ reg p.K +ᵤ reg 1).run
  ⟨r.out,u.steps+r.steps⟩

@[simp] theorem repeat_out (j : ℕ) : (p.repeatProgram j).out = reps p.K j := by
  simp only [repeatProgram, double_out, run_val, val, Op.result, reps]

theorem repeat_cost (n : ℕ) {j : ℕ} (hj : j ≤ p.s) :
    (p.repeatProgram j).steps ≤ 2+p.s*(2*2^p.s+2)+allowance (p.limit n) := by
  apply Nat.add_le_add (double_cost hj)
  apply expr_cost
  · have hp : 2^j ≤ 2^p.s := Nat.pow_le_pow_right (by decide) hj
    have hu : 2^p.s ≤ p.R := Nat.le_mul_of_pos_left _ (by decide : 0 < 2)
    simp [fits, limit]
    omega
  · simp [leaves]

end A52.Plan
