module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker.Infinite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker.Sphere
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair

/-! Unfinished exact-point annuli cost a square root of the joint
mismatch probability. Their tail disappears at every fixed word length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker

open Filter Finset

open MeasureTheory
open OrderedPhase.Wick (abs_integral_mul_le_sqrt)

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    {μ : Measure Ω} {e U : I → ℕ → Ω → ℝ} {A C ρ : ℝ}

/-- A mixture of points and marked slots. At a marked slot the continuation
may be discarded once the microscopic scale is reached. For each fixed set
of balls the fourth moments of products need only be bounded in the depth. -/
structure PointFamily (μ : Measure Ω) (e U : I → ℕ → Ω → ℝ) (A C ρ : ℝ) : Prop where
  cost : 0 ≤ A
  cap : 0 ≤ C
  rate : 0 ≤ ρ
  unit : ρ ≤ 1
  small : A * ρ < 1
  positive : ∀ i j, ∀ᵐ x ∂μ, e i j x ∈ Set.Icc (0:ℝ) 1
  joint : ∀ m, (∫ x, portions e m x ∂μ) ≤ (ρ ^ (∑ j, m j)) ^ 2
  integrable : ∀ S m, Integrable (weight e U S m) μ
  fourth : ∀ S : Finset I, ∃ D ≥ (0:ℝ), ∀ m : I → ℕ,
    Integrable (fun x => ((∏ i ∈ S, U i (m i) x) ^ 2) ^ 2) μ ∧
    (∫ x, ((∏ i ∈ S, U i (m i) x) ^ 2) ^ 2 ∂μ) ≤ D ^ 2
  annulus : ∀ S i, i ∉ S → ∀ m, (∀ᵐ x ∂μ, U i (m i) x ^ 2 ≤ C) ∨
    Annulus μ (weight e U S m) (U i (m i)) (U i (m i+1)) (e i (m i)) A C

theorem PointFamily.interval (h : PointFamily μ e U A C ρ) (m : I → ℕ) :
    ∀ᵐ x ∂μ, portions e m x ∈ Set.Icc (0:ℝ) 1 := by
  have he : ∀ᵐ x ∂μ, ∀ i, ∀ j ∈ range (m i), e i j x ∈ Set.Icc (0:ℝ) 1 :=
    eventually_all.mpr fun i => (eventually_all_finset _).mpr fun j _ => h.positive i j
  filter_upwards [he] with x hx
  have hn (i : I) (j : ℕ) (hj : j ∈ range (m i)) := (hx i j hj).1
  exact ⟨prod_nonneg fun i _ => prod_nonneg (hn i),
    prod_le_one₀ (fun i _ => prod_nonneg (hn i)) fun i _ =>
      prod_le_one₀ (hn i) fun j hj => (hx i j hj).2⟩

theorem PointFamily.nonneg (h : PointFamily μ e U A C ρ) (S : Finset I) (m : I → ℕ) :
    0 ≤ᵐ[μ] weight e U S m :=
  (h.interval m).mono fun _ hx => mul_nonneg hx.1 (sq_nonneg _)

theorem PointFamily.rough (h : PointFamily μ e U A C ρ) (S : Finset I) :
    ∃ D, ∀ m, moment μ e U S m ≤ D * ρ ^ (∑ j, m j) := by
  obtain ⟨D, hd, hD⟩ := h.fourth S
  refine ⟨D, ?_⟩
  intro m
  have hp : Integrable (portions e m) μ := by
    have hi := h.integrable ∅ m
    have he : weight e U ∅ m = portions e m := by
      ext x
      simp only [weight, prod_empty, one_pow, mul_one]
    rwa [he] at hi
  have hb : ∀ᵐ x ∂μ, (portions e m x)^2 ≤ portions e m x :=
    (h.interval m).mono fun _ hx => sq_le hx.1 hx.2
  have hsq := hp.mono_nonneg (hp.aestronglyMeasurable.pow 2)
    (ae_of_all _ fun _ => sq_nonneg _) hb
  have hc := (integral_mono_ae hsq hp hb).trans (h.joint m)
  have hh := abs_integral_mul_le_sqrt hsq (hD m).1
  rw [mul_comm D]
  exact (le_abs_self _).trans (hh.trans
    (mul_le_mul (Real.sqrt_le_iff.mpr ⟨pow_nonneg h.rate _, hc⟩)
      (Real.sqrt_le_iff.mpr ⟨hd, (hD m).2⟩) (Real.sqrt_nonneg _) (pow_nonneg h.rate _)))

theorem PointFamily.iteration [DecidableEq I] [IsFiniteMeasure μ] (h : PointFamily μ e U A C ρ) :
    UnboundedDepth (moment μ e U) A C ρ where
  cost := h.cost
  cap := h.cap
  rate := h.rate
  small := h.small
  joint m := by
    simpa only [moment, weight, prod_empty, one_pow, mul_one] using
      (h.joint m).trans (sq_le (pow_nonneg h.rate _) (pow_le_one₀ h.rate h.unit))
  rough := h.rough
  step S i hi m := by
    rcases h.annulus S i hi m with hstop | hstep
    · apply le_add_of_le_of_nonneg _ (mul_nonneg h.cost
        (integral_nonneg_of_ae (h.nonneg _ _)))
      unfold moment
      rw [← integral_const_mul]
      apply integral_mono_ae (h.integrable _ _) ((h.integrable _ _).const_mul _)
      filter_upwards [h.nonneg S m, hstop] with x hx hu
      rw [weight_insert e U m hi, mul_comm C]
      exact mul_le_mul_of_nonneg_left hu hx
    unfold moment
    simp only [weight_advance e U m hi, weight_insert e U m hi]
    exact hstep.bound (h.nonneg S m) ((h.positive i _).mono fun _ hx => hx.1)
      (h.integrable _ _)

/-- The same per-leg bound applies to mixed products of point and
marker readings, irrespective of their individual stopping depths. -/
theorem PointFamily.subproduct [IsFiniteMeasure μ] (h : PointFamily μ e U A C ρ)
    (S : Finset I) :
    (∫ x, (∏ i ∈ S, U i 0 x) ^ 2 ∂μ) ≤ (C / (1 - A * ρ)) ^ S.card := by
  classical
  simpa only [moment, weight, portions, Pi.zero_apply, range_zero, prod_empty, prod_const_one,
    one_mul] using h.iteration.initial S

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker
