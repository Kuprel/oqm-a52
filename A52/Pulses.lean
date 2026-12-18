import A52.Schedule
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Cast.Order.Field

/-! Constructive synthesis. A fixed pair of single-qubit phase angles, 1 and √2
radians, and their negatives suffice. The compiler uses only natural numbers.
The real numbers below occur only in the semantics and its proof. -/
namespace A52

/-- Stop increasing (a,b) as soon as a reaches L. One can always use L passes. -/
def pellStep (L : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 < L then (3*p.1 + 4*p.2, 2*p.1 + 3*p.2) else p

def pell (L : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | i+1 => pellStep L (pell L i)

structure PellSpec (L : ℕ) (p : ℕ × ℕ) : Prop where
  large : L ≤ p.1
  small : p.1 ≤ 7*L
  order : p.2 ≤ p.1
  identity : p.1^2 = 1 + 2*p.2^2

/-- All intermediate integers have magnitude at most 7L, even with unary storage. -/
theorem pell_loop {L : ℕ} (hL : 0 < L) (i : ℕ) :
    let p := pell L i
    min i L ≤ p.1 ∧ p.1 ≤ 7*L ∧ p.2 ≤ p.1 ∧ p.1^2 = 1 + 2*p.2^2 := by
  induction i with
  | zero => simp [pell]; omega
  | succ i ih =>
    simp only [pell, pellStep]
    generalize pell L i = p at ih ⊢
    obtain ⟨a,b⟩ := p
    simp only at ih ⊢
    obtain ⟨hi,ha,hb,he⟩ := ih
    have hp : 0 < a := Nat.pos_of_ne_zero fun h => by simp [h] at he; omega
    split
    · refine ⟨by simp only; omega, by simp only; omega, by simp only; omega, ?_⟩
      simp only
      nlinarith
    · exact ⟨by omega,ha,hb,he⟩

theorem pell_spec {L : ℕ} (hL : 0 < L) : PellSpec L (pell L L) := by
  obtain ⟨hl,ha,hb,he⟩ := pell_loop hL L
  exact ⟨by simpa using hl,ha,hb,he⟩

/-- Number of copies of the elementary signed pulse for a nonnegative fraction c/d. -/
def ticks (p : ℕ × ℕ) (c d : ℕ) : ℕ := 2*p.1*c/d

theorem ticks_le (p : ℕ × ℕ) {c d : ℕ} (hd : 0 < d) (h : c ≤ 2*d) :
    ticks p c d ≤ 4*p.1 := by
  have := Nat.mul_div_le (2*p.1*c) d
  apply le_of_mul_le_mul_left _ hd
  apply this.trans
  nlinarith [Nat.mul_le_mul_left (2*p.1) h]

noncomputable section

def delta (p : ℕ × ℕ) : ℝ := p.1 - (p.2 : ℝ)*Real.sqrt 2

variable {L : ℕ} {p : ℕ × ℕ}

theorem pulse_size (hL : 0 < L) (hp : PellSpec L p) :
    0 < delta p ∧ delta p ≤ 1/L ∧ 2*(p.1:ℝ)*delta p = 1 + delta p ^ 2 := by
  have ha : (L:ℝ) ≤ p.1 := by exact_mod_cast hp.large
  have he : (p.1:ℝ)^2 = 1 + 2*(p.2:ℝ)^2 := by exact_mod_cast hp.identity
  have h : delta p * ((p.1:ℝ) + (p.2:ℝ)*Real.sqrt 2) = 1 := by
    rw [delta, mul_comm, ← sq_sub_sq, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), he]
    ring
  have ha' : (L:ℝ) ≤ (p.1:ℝ) + (p.2:ℝ)*Real.sqrt 2 :=
    ha.trans (le_add_of_nonneg_right (by positivity))
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  have hpos : 0 < delta p :=
    pos_of_mul_pos_left (by rw [h]; norm_num) (hl.le.trans ha')
  refine ⟨hpos, (le_div_iff₀ hl).mpr ((mul_le_mul_of_nonneg_left ha' hpos.le).trans_eq h), ?_⟩
  unfold delta at h ⊢
  linarith

/-- Accuracy for c/d ≤ 2. In particular this never asks the controller to evaluate √2. -/
theorem ticks_error (hL : 0 < L) (hp : PellSpec L p) {c d : ℕ}
    (hd : 0 < d) (hc : c ≤ 2*d) :
    |ticks p c d * delta p - c/(d:ℝ)| ≤ 3/L := by
  obtain ⟨h0,h1,h2⟩ := pulse_size hL hp
  have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hδ : delta p ≤ 1 := h1.trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
  have hδ2 : delta p^2 ≤ 1/L := by
    rw [sq]
    exact (mul_le_of_le_one_right h0.le hδ).trans h1
  have hc' : (c:ℝ)/d ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast hc
  let x := (c:ℝ)/d
  have hx : 0 ≤ x := by unfold x; positivity
  have ht : (ticks p c d : ℝ) ≤ 2*p.1*x := by
    unfold x ticks
    rw [← mul_div_assoc]
    exact (Nat.cast_div_le (m := 2*p.1*c) (n := d)).trans_eq (by push_cast; ring)
  have ht' : 2*p.1*x ≤ (ticks p c d : ℝ) + 1 := by
    unfold x
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm _ (d:ℝ)]
    exact_mod_cast (Nat.lt_mul_div_succ (2*p.1*c) hd).le
  have he : 2*p.1*x * delta p = x + x*delta p^2 := by
    linarith only [congrArg (fun b : ℝ => b*x) h2]
  change |(ticks p c d:ℝ)*delta p - x| ≤ _
  rw [abs_le, show (3:ℝ)/L = 3 * (1/L) by ring]
  constructor
  · linarith [mul_le_mul_of_nonneg_right ht' h0.le, mul_nonneg hx (sq_nonneg (delta p))]
  · have hb : x * delta p^2 ≤ 2 * (1/L) := mul_le_mul hc' hδ2 (sq_nonneg _) (by norm_num)
    linarith [mul_le_mul_of_nonneg_right ht h0.le, show (0:ℝ) ≤ 1/L by positivity]

end
end A52
