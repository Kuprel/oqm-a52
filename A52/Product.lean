import A52.Stability

/-! A first-order formula in operator norm. The order in the list is matrix
order (the last factor acts first). No commutation hypothesis is required. -/
noncomputable section
namespace A52

open scoped Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem mul_error {U V U' V' : Op ι} (hu : U ∈ unitary (Op ι))
    (hv : V' ∈ unitary (Op ι)) :
    ‖U * V - U' * V'‖ ≤ ‖U - U'‖ + ‖V - V'‖ := by
  rw [show U * V - U' * V' = (U-U')*V' + U*(V-V') by noncomm_ring]
  apply (norm_add_le _ _).trans
  rw [CStarRing.norm_mul_mem_unitary _ hv, CStarRing.norm_mem_unitary_mul _ hu]

theorem run_change {X : Op ι} (hx : X ∈ skewAdjoint (Op ι)) (h : ‖X‖ ≤ 1)
    (s t : ℝ) : ‖run X s - run X t‖ ≤ |s - t| := by
  have aux (a b : ℝ) (hab : b ≤ a) : ‖run X a - run X b‖ ≤ a-b := by
    rw [show run X a - run X b = (run X (a-b) - 1) * run X b by
      rw [sub_mul, one_mul, ← run_add, sub_add_cancel],
      CStarRing.norm_mul_mem_unitary _ (run_unit hx b)]
    exact (run_close hx (sub_nonneg.mpr hab)).trans
      (mul_le_of_le_one_right (sub_nonneg.mpr hab) h)
  rcases le_total t s with he|he
  · rw [abs_of_nonneg (sub_nonneg.mpr he)]
    exact aux _ _ he
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr he)]
    exact aux _ _ he

theorem prod_unit {J : Type} (l : List J) (U : J → Op ι)
    (hu : ∀ i, U i ∈ unitary (Op ι)) :
    (l.map U).prod ∈ unitary (Op ι) := by
  induction l with
  | nil => exact one_mem _
  | cons i l ih => exact (unitary _).mul_mem (hu i) ih

theorem prod_error {J : Type} (l : List J) (U V : J → Op ι)
    (hu : ∀ i, U i ∈ unitary (Op ι)) (hv : ∀ i, V i ∈ unitary (Op ι))
    {e : ℝ} (he : ∀ i, ‖U i - V i‖ ≤ e) :
    ‖(l.map U).prod - (l.map V).prod‖ ≤ l.length * e := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_comm (_ * e) e]
    exact (mul_error (hu i) (prod_unit l V hv)).trans (add_le_add (he i) ih)

theorem run_linear {X : Op ι} (hx : X ∈ skewAdjoint (Op ι)) {t : ℝ} (ht : 0 ≤ t) :
    ‖run X t - 1 - t • X‖ ≤ (t * ‖X‖)^2 := by
  have h := rel_linear hx (zero_mem (skewAdjoint (Op ι))) ht
  simp only [rel, neg_zero, run, smul_zero, NormedSpace.exp_zero, one_mul,
    sub_zero, norm_zero, zero_add] at h
  exact h.trans_eq (by ring)

variable {J : Type} (X : J → Op ι) (hx : ∀ i, X i ∈ skewAdjoint (Op ι))
  (hb : ∀ i, ‖X i‖ ≤ 1)

include hb in
theorem sum_bound (l : List J) : ‖(l.map X).sum‖ ≤ l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ, add_comm _ 1]
    exact (norm_add_le _ _).trans (add_le_add (hb _) ih)

include hx hb in
theorem prod_linear (l : List J) {t : ℝ} (ht : 0 ≤ t) :
    ‖(l.map fun i => run (X i) t).prod - 1 - t • (l.map X).sum‖ ≤
      (t * l.length)^2 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    let U := run (X i) t
    let V := (l.map fun i => run (X i) t).prod
    let S := (l.map X).sum
    have h1 : ‖U - 1 - t • X i‖ ≤ t^2 :=
      (run_linear (hx i) ht).trans (pow_le_pow_left₀ (by positivity)
        (mul_le_of_le_one_right ht (hb i)) _)
    have h2 : ‖U * (V - 1 - t • S)‖ ≤ (t * l.length)^2 := by
      rwa [CStarRing.norm_mem_unitary_mul _ (run_unit (hx i) t)]
    have h3 : ‖(U-1) * (t • S)‖ ≤ t * (t * l.length) := by
      apply (norm_mul_le _ _).trans
      rw [norm_smul, Real.norm_of_nonneg ht]
      exact mul_le_mul ((run_close (hx i) ht).trans (mul_le_of_le_one_right ht (hb i)))
        (mul_le_mul_of_nonneg_left (sum_bound X hb l) ht) (by positivity) ht
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, List.length_cons,
      Nat.cast_succ]
    change ‖U*V - 1 - t • (X i + S)‖ ≤ _
    rw [show U*V - 1 - t • (X i + S) = (U - 1 - t • X i) +
      U * (V - 1 - t • S) + (U - 1) * (t • S) by
        rw [smul_add, mul_sub, mul_sub, mul_one, sub_mul, one_mul]
        abel]
    apply (norm_add_le _ _).trans
    apply (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3).trans
    linarith [show 0 ≤ t^2 * l.length by positivity]

theorem run_pow (Y : Op ι) (u : ℝ) (q : ℕ) : run Y u ^ q = run Y (q * u) := by
  induction q with
  | zero => simp
  | succ q ih => rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, run_add]

include hx hb in
/-- q steps of the ordered product, including an error e for each compiled factor. -/
theorem product_bound (l : List J) {t : ℝ} (ht : 0 ≤ t) {q : ℕ} (hq : 0 < q)
    (U : J → Op ι) (hu : ∀ i, U i ∈ unitary (Op ι))
    {e : ℝ} (he : ∀ i, ‖U i - run (X i) (t/q)‖ ≤ e) :
    ‖(l.map U).prod ^ q - run (l.map X).sum t‖ ≤
      q * (l.length * e) + 2 * (t * l.length)^2 / q := by
  let u := t / (q : ℝ)
  let Y := (l.map X).sum
  let V := (l.map fun i => run (X i) u).prod
  have hY : Y ∈ skewAdjoint (Op ι) := by
    unfold Y
    clear he
    induction l with
    | nil => exact zero_mem _
    | cons i l ih => exact add_mem (hx i) ih
  have hq' : (q : ℝ) ≠ 0 := by positivity
  have h0 : 0 ≤ u := by unfold u; positivity
  have h1 : ‖V - run Y u‖ ≤ (u * l.length)^2 + (u * l.length)^2 := by
    rw [show V - run Y u = (V - 1 - u • Y) - (run Y u - 1 - u • Y) by abel]
    exact norm_sub_le_of_le (prod_linear X hx hb l h0) ((run_linear hY h0).trans
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (sum_bound X hb l) h0) _))
  have h2 := prod_error l U (fun i => run (X i) u) hu (fun i => run_unit (hx i) u) he
  have h3 : ‖(l.map U).prod - run Y u‖ ≤ l.length * e +
      ((u * l.length)^2 + (u * l.length)^2) := by
    rw [show (l.map U).prod - run Y u = ((l.map U).prod - V) + (V - run Y u) by abel]
    exact (norm_add_le _ _).trans (add_le_add h2 h1)
  have h4 := (repeated_dist (prod_unit l U hu) (run_unit hY u) q).trans
    (mul_le_mul_of_nonneg_left h3 (by positivity))
  rw [run_pow, show (q:ℝ)*u = t by unfold u; field_simp] at h4
  apply h4.trans_eq
  unfold u
  field_simp
  ring

end A52
