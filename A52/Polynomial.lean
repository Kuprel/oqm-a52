import A52.Resources

/-! The gate and bit counts have a single polynomial majorant. Its coefficient
and degree are chosen before *all* sizes, precisions and measurement outcomes.
This separate closure proof keeps the main theorem independent of the
particular formulas chosen for the controller. -/
namespace A52

abbrev SizeFunction := (m : ℕ) → Plan m → ℕ → ℕ

def sizeVar (m : ℕ) (p : Plan m) (n : ℕ) := n+m+p.T+2^p.s+1

def Poly (f : SizeFunction) : Prop :=
  ∃ c d : ℕ, ∀ m (p : Plan m) n, f m p n ≤ c*(sizeVar m p n)^d

namespace Poly
variable {f g : SizeFunction}

theorem constant (a : ℕ) : Poly (fun _ _ _ => a) :=
  ⟨a,0,by simp⟩

theorem linear (h : ∀ m (p : Plan m) n, f m p n ≤ sizeVar m p n) : Poly f :=
  ⟨1,1,by simpa using h⟩

theorem add (hf : Poly f) (hg : Poly g) :
    Poly (fun m p n => f m p n + g m p n) := by
  obtain ⟨c,d,h⟩ := hf
  obtain ⟨a,b,r⟩ := hg
  refine ⟨c+a,max d b,fun m p n => ?_⟩
  rw [add_mul]
  have hp : 0 < sizeVar m p n := Nat.succ_pos _
  exact Nat.add_le_add ((h m p n).trans (Nat.mul_le_mul_left c
      (Nat.pow_le_pow_right hp (le_max_left _ _))))
    ((r m p n).trans (Nat.mul_le_mul_left a (Nat.pow_le_pow_right hp (le_max_right _ _))))

theorem mul (hf : Poly f) (hg : Poly g) :
    Poly (fun m p n => f m p n * g m p n) := by
  obtain ⟨c,d,h⟩ := hf
  obtain ⟨a,b,r⟩ := hg
  refine ⟨c*a,d+b,fun m p n => ?_⟩
  exact (Nat.mul_le_mul (h m p n) (r m p n)).trans_eq (by rw [pow_add]; ring)

theorem power (d : ℕ) (hf : Poly f) : Poly (fun m p n => (f m p n)^d) := by
  obtain ⟨a,b,h⟩ := hf
  refine ⟨a^d,b*d,fun m p n => ?_⟩
  apply (Nat.pow_le_pow_left (h m p n) d).trans_eq
  rw [mul_pow, pow_mul]

end Poly

/-- All closure steps are proofs about natural-number inequalities. -/
local macro "poly_bound" : tactic =>
  `(tactic| with_reducible (repeat' (first | assumption | apply Poly.constant | apply Poly.add | apply Poly.mul | apply Poly.power)))

theorem work_polynomial : Poly (fun _ p n => p.workBound n) := by
  have hn : Poly (fun _ _ n => n) := Poly.linear fun m p n => by
    unfold sizeVar
    exact ((Nat.le_add_right n m).trans (Nat.le_add_right _ _)).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have hm : Poly (fun m _ _ => m) := Poly.linear fun m p n => by
    unfold sizeVar
    exact ((Nat.le_add_left m n).trans (Nat.le_add_right _ _)).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have ht : Poly (fun _ p _ => p.T) := Poly.linear fun m p n => by
    unfold sizeVar
    exact (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have hu : Poly (fun _ p _ => 2^p.s) := Poly.linear fun m p n =>
    (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have hs : Poly (fun _ p _ => p.s) := Poly.linear fun m p n =>
    Nat.lt_two_pow_self.le.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  have hk : Poly (fun _ p _ => p.K) := by unfold Plan.K scale; poly_bound
  have hN : Poly (fun _ p _ => p.N) := by unfold Plan.N shots; poly_bound
  have hr : Poly (fun _ p _ => p.R) := by unfold Plan.R; poly_bound
  have hd : Poly (fun _ p _ => p.D) := by unfold Plan.D; poly_bound
  have hb : Poly (fun _ p _ => p.B) := by unfold Plan.B; poly_bound
  have hq : Poly (fun _ p _ => p.q) := by unfold Plan.q; poly_bound
  have hl : Poly (fun _ p _ => p.L) := by unfold Plan.L; poly_bound
  have hx : Poly (fun _ p n => p.limit n) := by unfold Plan.limit; poly_bound
  have ha : Poly (fun _ p n => Counter.allowance (p.limit n)) := by
    unfold Counter.allowance
    poly_bound
  have hg : Poly (fun _ p n => p.rotationSize n) := by unfold Plan.rotationSize; poly_bound
  have hst : Poly (fun _ p n => p.stepSize n) := by unfold Plan.stepSize; poly_bound
  have hsh : Poly (fun _ p n => p.shotSize n) := by unfold Plan.shotSize; poly_bound
  have hrot : Poly (fun _ p n => p.rotationWork n) := by unfold Plan.rotationWork; poly_bound
  have hbl : Poly (fun _ p n => p.blockWork n) := by unfold Plan.blockWork; poly_bound
  have harm : Poly (fun _ p n => p.armWork n) := by unfold Plan.armWork; poly_bound
  have hshot : Poly (fun _ p n => p.shotWork n) := by unfold Plan.shotWork; poly_bound
  have hio : Poly (fun _ p n => p.ioWork n) := by unfold Plan.ioWork; poly_bound
  have hstart : Poly (fun _ p n => p.startupBound n) := by unfold Plan.startupBound; poly_bound
  have hstage : Poly (fun _ p n => p.stageBound n) := by unfold Plan.stageBound; poly_bound
  unfold Plan.workBound
  poly_bound

end A52
