import A52.Frame

/-! Concrete Pauli strings, with no assumption on the locations of their supports. -/
noncomputable section
namespace A52

open Matrix Complex
open scoped Kronecker Matrix.Norms.L2Operator

structure System where
  H : Type
  [fin : Fintype H]
  [dec : DecidableEq H]
  [pos : Nonempty H]
  W : Type
  [eqW : DecidableEq W]
  id : W
  P : W → Op H
  ident : P id = 1
  herm : ∀ w, star (P w) = P w
  square : ∀ w, P w * P w = 1
  orth : ∀ v w, tr (P v * P w) = if v = w then 1 else 0

attribute [instance] System.fin System.dec System.pos System.eqW

def spin : Fin 4 → Op (Fin 2) :=
  ![!![1, 0; 0, 1], !![0, 1; 1, 0], !![0, -I; I, 0], !![1, 0; 0, -1]]

def qubit : System where
  H := Fin 2
  W := Fin 4
  id := 0
  P := spin
  ident := by ext i j; fin_cases i <;> fin_cases j <;> simp [spin]
  herm := by
    intro w
    ext i j
    fin_cases w <;> fin_cases i <;> fin_cases j <;>
      simp [spin]
  square := by
    intro w
    ext i j
    fin_cases w <;> fin_cases i <;> fin_cases j <;>
      simp [spin, Matrix.mul_apply, Fin.sum_univ_two]
  orth := by
    intro v w
    fin_cases v <;> fin_cases w <;>
      norm_num [spin, tr, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

def tensor (U V : System) : System where
  H := U.H × V.H
  W := U.W × V.W
  id := (U.id, V.id)
  P w := U.P w.1 ⊗ₖ V.P w.2
  ident := by rw [U.ident, V.ident, one_kronecker_one]
  herm := by
    intro w
    rw [star_eq_conjTranspose, conjTranspose_kronecker, ← star_eq_conjTranspose,
      ← star_eq_conjTranspose, U.herm, V.herm]
  square := by
    intro w
    rw [← mul_kronecker_mul, U.square, V.square, one_kronecker_one]
  orth := by
    rintro ⟨v,w⟩ ⟨v',w'⟩
    rw [← mul_kronecker_mul, tr, trace_kronecker, Fintype.card_prod, Nat.cast_mul,
      ← div_mul_div_comm]
    change tr (U.P v * U.P v') * tr (V.P w * V.P w') = _
    rw [U.orth, V.orth]
    by_cases h : v = v' <;> by_cases h' : w = w' <;> simp [h, h']

def emptyRegister : System where
  H := Unit
  W := Unit
  id := ()
  P _ := 1
  ident := rfl
  herm _ := star_one _
  square _ := one_mul _
  orth _ _ := by simp

def register : ℕ → System
  | 0 => emptyRegister
  | n+1 => tensor qubit (register n)

theorem dimension (n : ℕ) : Fintype.card (register n).H = 2^n := by
  induction n with
  | zero => exact Fintype.card_unit
  | succ n ih =>
    change Fintype.card (Fin 2 × (register n).H) = _
    rw [Fintype.card_prod, Fintype.card_fin, ih, pow_succ']

/-- Selecting distinct known nonidentity Pauli strings supplies the abstract labels. -/
def pauliLabels (U : System) {J : Type} [DecidableEq J] (w : J → U.W)
    (hinj : Function.Injective w) (hid : ∀ a, w a ≠ U.id) : Labels U.H J where
  P a := (-I) • U.P (w a)
  skew := by
    intro a
    rw [skewAdjoint.mem_iff, star_smul, U.herm]
    simp
  bounded := by
    intro a
    have h : U.P (w a) ∈ unitary (Op U.H) := by
      rw [Unitary.mem_iff, U.herm, U.square]
      exact ⟨rfl, rfl⟩
    simp [norm_smul, CStarRing.norm_of_mem_unitary h]
  traceless := by
    intro a
    have h := U.orth (w a) U.id
    rw [U.ident, mul_one, if_neg (hid a)] at h
    unfold tr at *
    rw [trace_smul, smul_eq_mul, mul_div_assoc, h, mul_zero]
  orth := by
    intro j k
    rw [star_smul, U.herm, smul_mul_assoc, mul_smul_comm, smul_smul]
    have he : star (-I) * (-I) = 1 := by simp
    rw [he, one_smul, U.orth]
    simp only [hinj.eq_iff]

theorem label_unit (U : System) {J : Type} [DecidableEq J] (w : J → U.W)
    (hinj : Function.Injective w) (hid : ∀ a, w a ≠ U.id) (a : J) :
    (pauliLabels U w hinj hid).P a ∈ unitary (Op U.H) := by
  change (-I) • U.P (w a) ∈ _
  have hx : star (-I) * (-I) = 1 := by simp
  have hy : (-I) * star (-I) = 1 := by rw [mul_comm, hx]
  rw [Unitary.mem_iff, star_smul, U.herm]
  constructor
  · rw [smul_mul_assoc, mul_smul_comm, smul_smul, hx, one_smul, U.square]
  · rw [smul_mul_assoc, mul_smul_comm, smul_smul, hy, one_smul, U.square]

end A52
