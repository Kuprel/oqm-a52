import A52.Local
import A52.Channel
import A52.Compact
import A52.Stability
import A52.Learner
import A52.Pauli
import A52.Probe
import A52.Cost

/-!
Two fixed forward durations suffice for Hamiltonian learning.

See A52.implemented_fixed_minimum in A52/Implementation.lean for the
finite-gate protocol and uniform bit and gate bounds. The original
ideal protocol and theorem are retained below.

The two-arm experiment uses a maximally entangled pair in each arm.
The only unknown operations are the exponentials of the true generator
in 'baseline' and 'extended'. All other operations are known from the
labels, the round number and previous samples.
-/
noncomputable section
namespace A52

open scoped Matrix.Norms.L2Operator Kronecker

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype J] [DecidableEq J]

/-- Sign law from the actual squared-norm formula for the controlled swap probe. -/
def physical (F : Labels ι J) (x : J → ℝ) (T : ℕ) : Oracle J :=
  fun j y a =>
    let K := scale T (Fintype.card J)
    let A := extended (gen F x) (gen F y) T (gap K) ^ reps K j
    let B := baseline (gen F x) (gen F y) T ^ reps K j
    2 * plusProb (B ⊗ₖ A) ((star (F.P a) * A) ⊗ₖ B) - 1

theorem physical_eq (F : Labels ι J) (hF : ∀ a, F.P a ∈ unitary (Op ι))
    (x : J → ℝ) (T : ℕ) : physical F x T = means F x T := by
  funext j y a
  unfold physical means signal
  dsimp only
  rw [born _ _ _ (hF a)
    (pow_mem (extended_unit (gen_skew F x) (gen_skew F y) _ _) _)
    (pow_mem (baseline_unit (gen_skew F x) (gen_skew F y) _) _)]
  ring

/-- Failure probability for the specified physical experiment. -/
def risk (F : Labels ι J) (x : J → ℝ) (T s : ℕ) : ℝ :=
  let m := Fintype.card J
  let K := scale T m
  learn K (shots K m s) (physical F x T) (miss x s) s 0 0

theorem failure_bound (F : Labels ι J) (hF : ∀ a, F.P a ∈ unitary (Op ι))
    (x : J → ℝ) (hx : ∀ a, |x a| ≤ 1) {T : ℕ} (hT : 1 ≤ T) (s : ℕ) :
    risk F x T s ≤ 1/3 := by
  unfold risk
  rw [physical_eq F hF]
  exact robust F hx hT s (means_bound F x T) fun _ _ _ => by
    rw [sub_self, abs_zero]
    exact (tol_pos (scale_pos hT _)).le

/-- A52 for an arbitrary list of distinct nonidentity Pauli strings.
The choices of T and s precede the unknown coefficients. The time bound is
explicit, with s logarithmic in inverse precision. -/
theorem fixed_minimum (cut ε : ℝ) (hcut : 0 < cut) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ T s : ℕ, 1 ≤ T ∧ cut < (T : ℝ) ∧ (T : ℝ) < cut+2 ∧
      radius s ≤ ε ∧ (2:ℝ)^s ≤ 2/ε ∧
      ∀ n m : ℕ, cut < gap (scale T m) + T ∧
        cost T m s ≤ 12 * T * m * shots (scale T m) m s / ε ∧
        ∀ (w : Fin m → (register n).W) (hinj : Function.Injective w)
          (hid : ∀ a, w a ≠ (register n).id) (x : Fin m → ℝ),
          (∀ a, |x a| ≤ 1) →
          risk (pauliLabels (register n) w hinj hid) x T s ≤ 1/3 := by
  let T := ⌈cut⌉₊ + 1
  have hT : 1 ≤ T := Nat.le_add_left _ _
  have ht : cut < (T : ℝ) := by
    unfold T
    push_cast
    linarith [Nat.le_ceil cut]
  have htu : (T : ℝ) < cut+2 := by
    unfold T
    push_cast
    linarith [Nat.ceil_lt_add_one hcut.le]
  obtain ⟨s, hs, hs'⟩ := choose_stages he he'
  refine ⟨T, s, hT, ht, htu, hs, hs', ?_⟩
  intro n m
  refine ⟨by linarith [gap_pos (scale_pos hT m)], ?_, ?_⟩
  · apply (cost_le hT m s).trans
    apply (mul_le_mul_of_nonneg_left hs' (by positivity :
      0 ≤ 6 * (T : ℝ) * m * shots (scale T m) m s)).trans
    exact le_of_eq (by ring)
  · intro w hinj hid x hx
    exact failure_bound _ (label_unit _ w hinj hid) x hx hT s

#print axioms fixed_minimum
#print axioms robust

end A52
