import A52.Stacks

/-! Straight-line arithmetic over unary registers. The leaves of a formula
are reads of supplied input words, literal constants or previously computed
registers. Each load is charged a complete copy. -/
namespace A52.Counter

inductive Expr where
  | reg (x : ℕ)
  | bin (op : Op) (a b : Expr)
  deriving Repr

namespace Expr

/-- Execute a fixed register formula on the supplied unary words. -/
def onBits : Expr → Run Stack.Bits
  | .reg x => Stack.pushAll [] (Stack.encode x)
  | .bin op a b =>
    let l := onBits a
    let r := onBits b
    let u := Stack.applyOp op l.out r.out
    ⟨u.out,l.steps+r.steps+u.steps+1⟩

/-- Interpret the output word by its length. This is the denotation of
a unary register. It requires no conversion to binary in the controller. -/
def run (e : Expr) : Run ℕ :=
  let u := e.onBits
  ⟨u.out.length,u.steps⟩

theorem onBits_correct (e : Expr) : e.onBits = Stack.record e.run := by
  induction e with
  | reg x =>
    have h : (reg x).onBits = Stack.record (add 0 x) := Stack.push_eq 0 x
    simp only [run, h, Stack.record, Stack.encode, List.length_replicate]
  | bin o a b ha hb =>
    rw [run, onBits, ha, hb]
    simp only [Stack.record, Stack.apply_eq]
    simp only [Stack.encode, List.length_replicate]

theorem run_reg (x : ℕ) : (reg x).run = add 0 x := by
  have h : (reg x).onBits = Stack.record (add 0 x) := Stack.push_eq 0 x
  simp only [run, h, Stack.record, Stack.encode, List.length_replicate]

theorem run_bin (op : Op) (a b : Expr) : (bin op a b).run =
    let u := op.execute a.run.out b.run.out
    ⟨u.out,a.run.steps+b.run.steps+u.steps+1⟩ := by
  rw [run, onBits, a.onBits_correct, b.onBits_correct]
  simp only [Stack.record, Stack.apply_eq]
  simp only [Stack.encode, List.length_replicate]

def val : Expr → ℕ
  | .reg x => x
  | .bin op a b => op.result a.val b.val

def leaves : Expr → ℕ
  | .reg _ => 1
  | .bin _ a b => a.leaves + b.leaves

def fits (B : ℕ) : Expr → Prop
  | .reg x => x ≤ B
  | .bin _ a b => a.fits B ∧ b.fits B

@[simp] theorem run_val (e : Expr) : e.run.out = e.val := by
  induction e with
  | reg => simp [run_reg, val]
  | bin op a b ha hb => simp only [run_bin, ha, hb, Op.correct, val]

theorem nonempty (e : Expr) : 1 ≤ e.leaves := by
  induction e with
  | reg => rfl
  | bin op a b ha hb => rw [leaves]; omega

theorem bound (e : Expr) {B : ℕ} (h : e.fits B) :
    e.val + 1 ≤ (B+1)^e.leaves ∧
    e.run.steps + 10*((B+1)^e.leaves)^2 ≤ 16*e.leaves*((B+1)^e.leaves)^2 := by
  induction e with
  | reg x =>
    change x ≤ B at h
    simp only [val, leaves, pow_one, run_reg, add_eq]
    exact ⟨by omega, by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) (B+1)]⟩
  | bin op a b ha hb =>
    rw [fits] at h
    obtain ⟨ha',ca⟩ := ha h.1
    obtain ⟨hb',cb⟩ := hb h.2
    have hab : (a.val+1)*(b.val+1) ≤ (B+1)^(a.leaves+b.leaves) := by
      rw [pow_add]
      exact Nat.mul_le_mul ha' hb'
    refine ⟨(op.size _ _).trans hab, ?_⟩
    simp only [run_bin, run_val, leaves]
    let P := ((B+1)^(a.leaves+b.leaves))^2
    have hl : ((B+1)^a.leaves)^2 ≤ P := by unfold P; gcongr <;> omega
    have hr : ((B+1)^b.leaves)^2 ≤ P := by unfold P; gcongr <;> omega
    have hca : a.run.steps ≤ (16*a.leaves-10)*P := by
      have hm := a.nonempty
      apply le_trans _ (Nat.mul_le_mul_left _ hl)
      rw [Nat.sub_mul]
      omega
    have hcb : b.run.steps ≤ (16*b.leaves-10)*P := by
      have hm := b.nonempty
      apply le_trans _ (Nat.mul_le_mul_left _ hr)
      rw [Nat.sub_mul]
      omega
    have hop : (op.execute a.val b.val).steps ≤ 8*P :=
      (op.cost _ _).trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hab 2))
    have hm : 10 ≤ 16*a.leaves := by have := a.nonempty; omega
    have hn : 10 ≤ 16*b.leaves := by have := b.nonempty; omega
    have hpos : 0 < P := by unfold P; positivity
    have hma : 10*P ≤ 16*a.leaves*P := Nat.mul_le_mul_right P hm
    have hmb : 10*P ≤ 16*b.leaves*P := Nat.mul_le_mul_right P hn
    rw [Nat.sub_mul] at hca hcb
    change _ + 10*P ≤ 16*(a.leaves+b.leaves)*P
    rw [Nat.mul_add 16, Nat.add_mul]
    omega

end Expr

/-- A uniform allowance for the fixed formulas used by the controller. -/
def allowance (B : ℕ) := 16*64*((B+1)^64)^2

theorem expr_cost (e : Expr) {B : ℕ} (h : e.fits B) (hs : e.leaves ≤ 64) :
    e.run.steps ≤ allowance B := by
  apply le_trans (Nat.le_add_right _ _) ((e.bound h).2.trans ?_)
  unfold allowance
  gcongr
  omega

end A52.Counter
