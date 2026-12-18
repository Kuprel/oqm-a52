import A52.Local
import A52.Equations
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Parameters for a completely specified choice of stage count. The
controller is given only the resulting integers T,s. Both real-valued design
parameters are external specifications of time and accuracy. -/
noncomputable section
namespace A52

def stages (ε : ℝ) := ⌊Real.log (2/ε) / Real.log 2⌋₊

def design (cut ε : ℝ) (m : ℕ) : Plan m :=
  ⟨⌈cut⌉₊ + 1, stages ε, Nat.le_add_left _ _⟩

theorem stages_spec {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    radius (stages ε) ≤ ε ∧ (2:ℝ)^stages ε ≤ 2/ε ∧
      (stages ε:ℝ) ≤ Real.log (2/ε) / Real.log 2 := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn : 0 ≤ Real.log (2/ε) / Real.log 2 :=
    div_nonneg (Real.log_nonneg (by rw [le_div_iff₀ he]; linarith)) hp.le
  have h : (stages ε:ℝ) ≤ Real.log (2/ε) / Real.log 2 := Nat.floor_le hn
  refine ⟨?_,?_,h⟩
  · have h' : Real.log (2/ε) / Real.log 2 < (stages ε:ℝ) + 1 :=
      Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hp] at h'
    have hh : 2/ε ≤ (2:ℝ)^(stages ε + 1) := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow,
        Nat.cast_succ]
      exact h'.le
    rw [radius, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ he, pow_succ] at hh
    linarith
  · rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]
    exact (le_div_iff₀ hp).mp h

namespace Plan
variable {m n : ℕ} (p : Plan m) (w : Table n m)

/-- The two durations, loaded registers and the serial behavior of every
generated shot. All equalities are independent of the measured outcomes. -/
def execution (cut : ℝ) : Prop :=
  (fun a i => Fields.label (Fields.table w a i)) = w ∧
  p.precompute.out = p.registers ∧
  p.duration false = p.T ∧ p.duration true = gap (scale p.T m) + p.T ∧
  (∀ e, cut < p.duration e) ∧
  (∀ j < p.s, ∀ (v : Counts m) (a : Fin m),
    let msg := p.packet w j v a
    let c := (p.make w j v a).out
    msg.read n = some c ∧
    msg.schedule n = some (List.replicate (reps p.K j) false ++
                           List.replicate (reps p.K j) true) ∧
    ∀ X : Mat n, p.receiveState X msg = some (p.finalState X c) ∧
      (p.play X c.first (prepare n,0)).2 = 0 ∧ (p.play X c.second (prepare n,0)).2 = 0 ∧
      (∀ f g : ℕ → unitary ℂ, p.phasedMean X c f g = p.signMean X c) ∧
      (X ∈ skewAdjoint (Mat n) →
        p.prob X msg true - p.prob X msg false = p.compiledMean w X j v a)) ∧
  (∀ (t : p.Tape) (j : ℕ) (a : Fin m),
    let v := p.state w t j a
    let k := ∑ i : Fin p.N, if t j a i then 1 else (0:ℕ)
    let r := 1 + 2^j / p.K
    p.state w t (j+1) a =
      min (2*p.D) ((v*p.N*r + 2*k*p.K*p.D - p.N*p.K*p.D) / (p.N*r))) ∧
  (∀ t : p.Tape, Fields.scan (p.output w t) 0 =
      some (p.D :: List.ofFn (p.state w t p.s)) ∧ p.traffic w t ≤ p.totalBits w t)

theorem execution_eq {cut : ℝ} (h : cut < p.T) : p.execution w cut := by
  refine ⟨Fields.table_eq w,p.registers_eq,rfl,rfl,fun e => (p.durations h e).1,?_,
    p.feedback_eq w,fun t => ⟨p.output_read w t,p.traffic_le w t⟩⟩
  intro j _ v a
  refine ⟨?_,p.packet_schedule w j v a,?_⟩
  · rw [packet, source_eq, Shot.receive_send]
  · intro X
    obtain ⟨hB,hA⟩ := p.scratch_clean w X j v a
    exact ⟨p.receive_packet w X j v a,hB,hA,fun f g => p.channel_invariance X _ f g,
      fun hx => p.readout_eq w hx j v a⟩

theorem elapsed_le {ε : ℝ} (hu : (2:ℝ)^p.s ≤ 2/ε) (t : p.Tape) :
    p.elapsed w t ≤ 12 * (p.T:ℝ) * m * p.N / ε := by
  rw [elapsed_eq, time_eq]
  apply (cost_le p.positive m p.s).trans
  apply (mul_le_mul_of_nonneg_left hu (by positivity :
    0 ≤ 6*(p.T:ℝ)*m*shots (scale p.T m) m p.s)).trans
  unfold N K
  exact le_of_eq (by ring)

open scoped Classical
/-- A distribution over all bit histories and a single simultaneous
accuracy event on the decoded output bits. -/
def accurate (X : Mat n) (x : Fin m → ℝ) (ε : ℝ) : Prop :=
  (∀ b, 0 ≤ p.joint w X b) ∧ (∑ b, p.joint w X b) = 1 ∧
  2/3 ≤ ∑ b : p.History p.s,
    if ∀ a, |x a - p.estimate w b a| ≤ ε then p.joint w X b else 0

theorem accurate_of_precision (F : Labels (Space n) (Fin m))
    (hw : ∀ a, F.P a = (-Complex.I) • string (w a)) (x : Fin m → ℝ)
    (hx : ∀ a, |x a| ≤ 1) {ε : ℝ} (he : radius p.s ≤ ε) :
    p.accurate w (gen F x) x ε := by
  obtain ⟨nonneg,unit,ok⟩ := p.history_success w F hw x hx he
  have eq := p.joint_eq w F hw x
  rw [p.probability_eq w F hw x] at ok
  exact ⟨fun b => (eq b) ▸ nonneg b,
    (Finset.sum_congr rfl (fun i _ => (eq i).symm)).trans unit, ok⟩

end Plan
end A52
