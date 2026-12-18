import A52.Transcript

/-! Classical interface. A label has a two-bit entry at each site. All
integer fields have a terminating zero. The output contains the common
denominator followed by the m unsigned grid indices. We account for the
initial tape, both directions of the command link and the outcome bits. -/
namespace A52
variable {m n : ℕ}

namespace Fields
def encode : List ℕ → List Bool
  | [] => []
  | x::xs => List.replicate x true ++ false :: encode xs

def scan : List Bool → ℕ → Option (List ℕ)
  | [], k => if k = 0 then some [] else none
  | true::l, k => scan l (k+1)
  | false::l, k => (scan l 0).map (k :: ·)

theorem marks (n k : ℕ) (l : List Bool) :
    scan (List.replicate n true ++ l) k = scan l (k+n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, scan, ih, show k+1+n=k+(n+1) by omega]

theorem decode (xs : List ℕ) : scan (encode xs) 0 = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [encode, marks, zero_add, scan, ih, Option.map_some]

theorem length (l : List ℕ) : (encode l).length = l.sum + l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [encode, List.length_append, List.length_replicate, List.length_cons,
      ih, List.sum_cons, List.length_cons]
    omega

def digits : Fin 4 → Bool × Bool := ![(false,false),(false,true),(true,false),(true,true)]
def label (d : Bool × Bool) : Fin 4 :=
  if d.1 then (if d.2 then 3 else 2) else (if d.2 then 1 else 0)

def table (w : Table n m) := fun a i => digits (w a i)
theorem table_eq (w : Table n m) : (fun a i => label (table w a i)) = w := by
  funext a i
  unfold table
  generalize w a i = z
  fin_cases z <;> rfl
end Fields

namespace Plan
variable (p : Plan m) (w : Table n m)

/-- Four size words, plus 2nm bits for the table. State initialization,
delivery of the two timing parameters, and writing the final answer are
separate passes. -/
def output (t : p.Tape) : List Bool :=
  Fields.encode (p.D :: List.ofFn (p.state w t p.s))

theorem output_read (t : p.Tape) :
    Fields.scan (p.output w t) 0 = some (p.D :: List.ofFn (p.state w t p.s)) :=
  Fields.decode _

def ioLength (t : p.Tape) :=
  (Fields.encode [n,m,p.T,p.s]).length + 2*n*m +
  (Fields.encode (List.ofFn p.initial)).length +
  (Fields.encode [p.T,p.K]).length + (p.output w t).length

theorem io_le (t : p.Tape) : 2 * p.ioLength w t ≤ p.ioWork n := by
  have h : ∑ a : Fin m, p.state w t p.s a ≤ m*(2*p.D) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun a _ => p.state_le w t p.s a)
  simp only [ioLength, output, Fields.length, List.length_cons, List.length_nil, List.sum_cons,
    List.sum_nil, List.sum_ofFn, List.length_ofFn, initial, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, ioWork]
  linarith only [h]

def traffic (t : p.Tape) :=
  2 * p.ioLength w t + ∑ j ∈ Finset.range p.s, ∑ a : Fin m,
    p.N * (2 * (p.packet w j (p.state w t j) a).size + 1)

theorem traffic_le (t : p.Tape) : p.traffic w t ≤ p.totalBits w t := by
  refine Nat.add_le_add ((p.io_le w t).trans (Nat.le_add_right _ _)) ?_
  refine Finset.sum_le_sum fun j _ => ?_
  unfold stage
  dsimp only
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine Finset.sum_le_sum fun a _ => ?_
  exact le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add
    (p.packet_steps w j (p.state w t j) a) (by decide : 1 ≤ 2)))
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

/-- Interpret the actual answer bits. Decoding succeeds on every tape. -/
noncomputable def estimate (b : p.History p.s) (a : Fin m) : ℝ :=
  let xs := (Fields.scan (p.output w (p.extend b)) 0).getD []
  ((xs.getD (a.val+1) 0 : ℝ) - xs.getD 0 0) / xs.getD 0 0

theorem estimate_eq (b : p.History p.s) (a : Fin m) :
    p.estimate w b a = p.value (p.state w (p.extend b) p.s a) := by
  simp only [estimate, output_read, Option.getD_some, value, cap,
    min_eq_right (p.state_le w (p.extend b) p.s a)]
  simp [List.getD, a.isLt]

open scoped Classical

theorem probability_eq (F : Labels (Space n) (Fin m))
    (hw : ∀ a, F.P a = (-Complex.I) • string (w a)) (x : Fin m → ℝ) (ε : ℝ) :
    p.successProbability w F x ε =
      ∑ b : p.History p.s,
        if ∀ a, |x a - p.estimate w b a| ≤ ε then p.joint w (gen F x) b else 0 := by
  unfold successProbability
  apply Finset.sum_congr rfl
  intro b _
  simp only [succeeds, estimate_eq, joint_eq p w F hw x]

end Plan
end A52
