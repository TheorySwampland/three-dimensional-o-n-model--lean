module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker.Iteration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker.Annulus

/-! Simultaneous bounds for the normalized sphere predictions. Each
unmatched annulus stays in the same joint expectation after shrinking. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker

open Filter Finset

open MeasureTheory

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
    {μ : Measure Ω} {L m : I → ℕ} {e U : I → ℕ → Ω → ℝ} {A C ρ : ℝ}

/-- All retained portions, including those of slots already stopped. -/
def portions (e : I → ℕ → Ω → ℝ) (m : I → ℕ) (x : Ω) : ℝ :=
  ∏ i, ∏ j ∈ range (m i), e i j x

/-- The outside weight seen when the next ball shrinks. -/
def weight (e U : I → ℕ → Ω → ℝ) (S : Finset I) (m : I → ℕ) (x : Ω) : ℝ :=
  portions e m x * (∏ i ∈ S, U i (m i) x) ^ 2

/-- The stopped second moment at arbitrary depths. -/
def moment (μ : Measure Ω) (e U : I → ℕ → Ω → ℝ) (S : Finset I) (m : I → ℕ) : ℝ :=
  ∫ x, weight e U S m x ∂μ

omit [MeasurableSpace Ω] in
theorem portions_advance (e : I → ℕ → Ω → ℝ) (m : I → ℕ) (i : I) (x : Ω) :
    portions e (advance m i) x = portions e m x * e i (m i) x := by
  have ht (j : I) : (∏ k ∈ range (advance m i j), e j k x) =
      (∏ k ∈ range (m j), e j k x) * (if i = j then e j (m j) x else 1) := by
    by_cases h : i = j
    · subst j
      rw [advance_self, prod_range_succ, ite_eq_left rfl]
    rw [advance_other h, ite_eq_right h, mul_one]
  simp only [portions, ht, prod_mul_distrib, prod_ite_eq, mem_univ, ite_true]

omit [MeasurableSpace Ω] in
theorem weight_insert (e U : I → ℕ → Ω → ℝ) (m : I → ℕ) {S : Finset I}
    {i : I} (hi : i ∉ S) (x : Ω) :
    weight e U (insert i S) m x = weight e U S m x * U i (m i) x ^ 2 := by
  rw [weight, weight, prod_insert hi, mul_pow, mul_comm (U i (m i) x ^ 2), mul_assoc]

omit [MeasurableSpace Ω] in
theorem weight_advance (e U : I → ℕ → Ω → ℝ) (m : I → ℕ) {S : Finset I}
    {i : I} (hi : i ∉ S) (x : Ω) :
    weight e U (insert i S) (advance m i) x =
      weight e U S m x * e i (m i) x * U i (m i + 1) x ^ 2 := by
  have hp : (∏ j ∈ S, U j (advance m i j) x) = ∏ j ∈ S, U j (m j) x := by
    apply prod_congr rfl
    intro j hj
    rw [advance_other (show i ≠ j from fun h => hi (h ▸ hj))]
  rw [weight_insert _ _ _ hi, advance_self, weight, weight, hp, portions_advance,
    mul_right_comm (portions e m x)]

/-- Data for pairwise separated balls. A ball is followed through L i
annuli and then stopped at its actual bounded microscopic marker. -/
structure Family (μ : Measure Ω) (L : I → ℕ) (e U : I → ℕ → Ω → ℝ) (A C ρ : ℝ) : Prop where
  cost : 0 ≤ A
  cap : 0 ≤ C
  rate : 0 ≤ ρ
  small : A * ρ < 1
  positive : ∀ i j, j < L i → 0 ≤ᵐ[μ] e i j
  joint : ∀ m ≤ L, (∫ x, portions e m x ∂μ) ≤ ρ ^ (∑ j, m j)
  integrable : ∀ S m, m ≤ L → Integrable (weight e U S m) μ
  terminal : ∀ i, ∀ᵐ x ∂μ, U i (L i) x ^ 2 ≤ C
  annulus : ∀ S i, i ∉ S → ∀ m ≤ L, m i < L i →
    Annulus μ (weight e U S m) (U i (m i)) (U i (m i+1)) (e i (m i)) A C

omit [DecidableEq I] in
theorem Family.weight_nonneg (h : Family μ L e U A C ρ) (S : Finset I) (hm : m ≤ L) :
    0 ≤ᵐ[μ] weight e U S m := by
  have ha : ∀ᵐ x ∂μ, ∀ i, ∀ j ∈ range (m i), 0 ≤ e i j x :=
    eventually_all.mpr fun i => (eventually_all_finset _).mpr fun j hj =>
      h.positive i j ((mem_range.mp hj).trans_le (hm i))
  filter_upwards [ha] with x hx
  exact mul_nonneg (prod_nonneg fun i _ => prod_nonneg (hx i)) (sq_nonneg _)

theorem Family.iteration [IsFiniteMeasure μ] (h : Family μ L e U A C ρ) :
    Iteration L (moment μ e U) A C ρ where
  cost := h.cost
  stop_bound := h.cap
  rate := h.rate
  small := h.small
  joint m hm := by simpa only [moment, weight, prod_empty, one_pow, mul_one] using h.joint m hm
  stop S i hi m hm ht := by
    unfold moment
    rw [← integral_const_mul]
    apply integral_mono_ae (h.integrable _ _ hm) ((h.integrable _ _ hm).const_mul _)
    filter_upwards [h.weight_nonneg S hm, h.terminal i] with x hx hu
    rw [weight_insert e U m hi, ht, mul_comm C]
    exact mul_le_mul_of_nonneg_left hu hx
  step S i hi m hm ht := by
    unfold moment
    simp only [weight_advance e U m hi]
    simp only [weight_insert e U m hi]
    exact (h.annulus S i hi m hm ht).bound (h.weight_nonneg S hm)
      (h.positive i _ ht) (h.integrable _ _ hm)

/-- Every subproduct of the normalized readings has an exponential
second-moment bound uniform in the radii and the number of balls. -/
theorem Family.subproduct [IsFiniteMeasure μ] (h : Family μ L e U A C ρ) (S : Finset I) :
    (∫ x, (∏ i ∈ S, U i 0 x) ^ 2 ∂μ) ≤ (C / (1 - A * ρ)) ^ S.card := by
  simpa only [moment, weight, portions, Pi.zero_apply, range_zero, prod_empty, prod_const_one,
    one_mul] using h.iteration.initial S

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker
