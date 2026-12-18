import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! An intentionally slow bit model. A natural is a unary stack (a string
of ones terminated by zero). Matching an empty/nonempty stack and taking
its tail costs one step, as does pushing a mark. A bounded number of
stacks suffices for each arithmetic operation. The counter of steps is
proof instrumentation, never a register the learner has to maintain. -/
namespace A52.Counter

structure Run (α : Type) where
  out : α
  steps : ℕ
  deriving Repr

def add (x : ℕ) : ℕ → Run ℕ
  | 0 => ⟨x,1⟩
  | y+1 =>
    let a := add x y
    ⟨a.out+1, a.steps+2⟩

def sub (x : ℕ) : ℕ → Run ℕ
  | 0 => ⟨x,1⟩
  | y+1 =>
    let a := sub x y
    ⟨a.out.pred, a.steps+2⟩

@[simp] theorem add_eq (x y : ℕ) : add x y = ⟨x+y,2*y+1⟩ := by
  induction y with
  | zero => simp [add]
  | succ y ih =>
    rw [add, ih]
    simp only [Nat.add_assoc]
    congr 1

@[simp] theorem sub_eq (x y : ℕ) : sub x y = ⟨x-y,2*y+1⟩ := by
  induction y with
  | zero => simp [sub]
  | succ y ih =>
    rw [sub, ih]
    simp only
    congr 1

/-- Repeated addition, with a fresh scan of y on every pass. -/
def mul (y : ℕ) : ℕ → Run ℕ
  | 0 => ⟨0,1⟩
  | x+1 =>
    let a := mul y x
    let b := add a.out y
    ⟨b.out, a.steps+b.steps+1⟩

@[simp] theorem mul_eq (x y : ℕ) : mul y x = ⟨x*y,x*(2*y+2)+1⟩ := by
  induction x with
  | zero => simp [mul]
  | succ x ih =>
    simp only [mul, ih, add_eq, Nat.succ_mul]
    congr 1
    omega

/-- Repeated subtraction. The decreasing stack supplies at most x iterations.
The comparison y ≤ x is performed by testing whether y-x is empty. -/
def divLoop (y : ℕ) : ℕ → ℕ → Run ℕ
  | 0, _ => ⟨0,1⟩
  | k+1, x =>
    let a := sub y x
    if a.out = 0 then
      let b := sub x y
      let c := divLoop y k b.out
      ⟨c.out+1, a.steps+b.steps+c.steps+3⟩
    else ⟨0,a.steps+2⟩

theorem div_loop {x y k : ℕ} (hy : 0 < y) (hx : x ≤ k) :
    (divLoop y k x).out = x / y ∧ (divLoop y k x).steps ≤ k*(4*k+5)+1 := by
  induction k generalizing x with
  | zero =>
    have : x = 0 := by omega
    simp [divLoop, this]
  | succ k ih =>
    simp only [divLoop, sub_eq, Nat.sub_eq_zero_iff_le]
    split
    next h =>
      obtain ⟨he,hb⟩ := ih (x := x-y) (by omega)
      simp only [he]
      exact ⟨(Nat.div_eq_sub_div hy h).symm, by nlinarith⟩
    next h =>
      simp only
      exact ⟨(Nat.div_eq_of_lt (by omega)).symm, by nlinarith⟩

def divide (x y : ℕ) : Run ℕ :=
  if y = 0 then ⟨0,1⟩ else
    let copy := add 0 x
    let r := divLoop y copy.out x
    ⟨r.out,copy.steps+r.steps+1⟩

theorem divide_spec (x y : ℕ) :
    (divide x y).out = x/y ∧ (divide x y).steps ≤ 8*(x+1)^2 := by
  by_cases hy : y = 0
  · simp [divide, hy]
    exact Nat.succ_le_of_lt (by positivity)
  obtain ⟨he,hb⟩ := div_loop (Nat.pos_of_ne_zero hy) (le_refl x)
  simp only [divide, if_neg hy, add_eq, zero_add, he, true_and]
  nlinarith

inductive Op where
  | plus | minus | times | quot | cap
  deriving Repr

def Op.result : Op → ℕ → ℕ → ℕ
  | .plus, x, y => x+y
  | .minus, x, y => x-y
  | .times, x, y => x*y
  | .quot, x, y => x/y
  | .cap, x, y => min x y

def Op.execute : Op → ℕ → ℕ → Run ℕ
  | .plus, x, y => add x y
  | .minus, x, y => sub x y
  | .times, x, y => mul y x
  | .quot, x, y => divide x y
  | .cap, x, y =>
    let a := sub x y
    let b := sub x a.out
    ⟨b.out,a.steps+b.steps⟩

theorem Op.correct (o : Op) (x y : ℕ) : (o.execute x y).out = o.result x y := by
  cases o <;> simp [execute, result, (divide_spec x y).1]
  omega

theorem Op.size (o : Op) (x y : ℕ) : o.result x y + 1 ≤ (x+1)*(y+1) := by
  cases o <;> simp only [result] <;> nlinarith [Nat.div_le_self x y, min_le_left x y,
    Nat.sub_le x y]

theorem Op.cost (o : Op) (x y : ℕ) :
    (o.execute x y).steps ≤ 8*((x+1)*(y+1))^2 := by
  have hx : x+1 ≤ (x+1)*(y+1) := Nat.le_mul_of_pos_right _ (by omega)
  have h : (x+1)*(y+1) ≤ ((x+1)*(y+1))^2 := Nat.le_self_pow (by decide) _
  have hd := (divide_spec x y).2.trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hx 2))
  cases o <;> simp only [execute, add_eq, sub_eq, mul_eq] <;> nlinarith [Nat.sub_le x y]

end A52.Counter
