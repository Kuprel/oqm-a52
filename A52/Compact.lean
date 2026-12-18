import A52.Controller

/-! Executable, compressed control descriptions for diagnostics. They use
native natural arithmetic and skip the idle suffix of the Pell loop. These
optimizations are unnecessary for the unary cost bound. -/
namespace A52

def untilLarge (L : ℕ) : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, p => p
  | i+1, p => if p.1 < L then untilLarge L i (pellStep L p) else p

theorem skip_idle (L k i : ℕ) : untilLarge L k (pell L i) = pell L (i+k) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [untilLarge, show i+(k+1) = (i+1)+k by omega, ← ih (i+1),
      show pell L (i+1) = pellStep L (pell L i) by rfl]
    by_cases h : (pell L i).1 < L
    · rw [if_pos h]
    · have h0 : pellStep L (pell L i) = pell L i := if_neg h
      rw [if_neg h, h0]
      have h1 : ∀ j, untilLarge L j (pell L i) = pell L i := by
        intro j
        cases j with
        | zero => rfl
        | succ j => rw [untilLarge, if_neg h]
      exact (h1 k).symm

structure Runs where
  one : ℕ
  negRoot : ℕ
  negOne : ℕ
  root : ℕ
  deriving Repr

def Runs.expand (r : Runs) : List Phase :=
  List.replicate r.one .one ++ List.replicate r.negRoot .negRoot ++
  List.replicate r.negOne .negOne ++ List.replicate r.root .root

namespace Plan
variable {m : ℕ} (p : Plan m)

def fastCoeffs := untilLarge p.L p.L (1,0)

theorem fast_eq : p.fastCoeffs = p.coeffs := by
  simpa only [fastCoeffs, coeffs, zero_add, pell] using skip_idle p.L p.L 0

def recipe (long : Bool) (v : ℕ) : Runs :=
  let s := p.fastCoeffs
  let f := fun u => ticks s (p.num long * u) (p.den long * p.D * p.q)
  let a := f p.D
  let b := f (p.cap v)
  ⟨a*s.1,a*s.2,b*s.1,b*s.2⟩

/-- Expanding the four integers recovers exactly the word in compile. -/
theorem recipe_correct (long : Bool) (v : ℕ) :
    (p.recipe long v).expand = p.phases long v := by
  rw [recipe, fast_eq]
  rfl

end Plan
end A52
