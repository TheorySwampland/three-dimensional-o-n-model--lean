module

public import ONModel3D.StatisticalMechanics.Stiffness.Local.Place
public import ONModel3D.StatisticalMechanics.ExternalField.Recovery.Update
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Secant
public import ONModel3D.StatisticalMechanics.Stiffness.Mark.Chart
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.Prod

/-! Resampling a finite window of a Gibbs state in a homogeneous field, for all
nonnegative measurable functions. The spins of the window forget their signs by
an average over independent uniform angles in the first quadrant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local

open MeasureTheory
open Mark (Axes)
open Color (cover)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open QFTModel.ONModel3D.StatisticalMechanics.ExternalField
open QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Recovery
open scoped InnerProductSpace ENNReal

variable {N : ℕ+} {β H : ℝ} {E : Axes N} {e : Spin N} {A : Finset Site}
  {ν : ProbabilityMeasure (SpinConfiguration N)} {G : SpinConfiguration N → ℝ≥0∞}

theorem continuous_exponent (β : ℝ) (e : Spin N) (H : ℝ) (A : Finset Site) :
    Continuous (exponent β e H A) :=
  (continuous_const.mul (Pressure.energy N (incidentBonds A)).continuous).add
    (continuous_const.mul (continuous_finsetSum _ fun x _ =>
      continuous_const.inner (continuous_subtypeVal.comp (continuous_apply x))))

theorem continuous_fill (A : Finset Site) (σ : SpinConfiguration N) :
    Continuous (fillRegion A σ) :=
  (continuous_fillRegion A).comp (continuous_const.prodMk continuous_id)

/-- The mass of the window with a given exterior. -/
def windowMass (β : ℝ) (e : Spin N) (H : ℝ) (A : Finset Site) (σ : SpinConfiguration N) : ℝ :=
  ∫ ξ, Real.exp (exponent β e H A (fillRegion A σ ξ)) ∂reference N A

/-- The conditional law of a window is the reference law with the Gibbs weight. -/
theorem fieldLaw_eq (β : ℝ) (e : Spin N) (H : ℝ) (A : Finset Site) (σ : SpinConfiguration N) :
    (fieldLaw β e H A σ).toMeasure = ((reference N A).tilted fun ξ =>
      exponent β e H A (fillRegion A σ ξ)).map (fillRegion A σ) := by
  have hm := (continuous_fill A σ).measurable
  have hw (ξ : Pattern N A) : tilt e H A (fillRegion A σ ξ) * weight β A (fun x => (σ x).val) ξ =
      Real.exp (exponent β e H A (fillRegion A σ ξ)) := by
    rw [tilt_apply, Pressure.weight_energy, ← Real.exp_add, exponent, add_comm]
  have hz := partition_pos (N := N) β A fun x => (σ x).val
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_
  rw [integral_map hm.aemeasurable F.continuous.aestronglyMeasurable, integral_tilted]
  refine (integral_fieldLaw β e H A F.toContinuousMap σ).trans ?_
  rw [Recovery.fieldResample_eq, resample, resample, finiteExpectation, finiteExpectation,
    div_div_div_cancel_right₀ hz.ne', ← integral_div]
  simp only [hw]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only [ContinuousMap.mul_apply, mul_assoc, hw, smul_eq_mul]
  change F _ * _ / _ = _
  ring

/-- The Gibbs equations in a window for nonnegative measurable functions. -/
theorem lintegral_window (hν : IsFieldGibbs β e H ν) (A : Finset Site) (hG : Measurable G) :
    ∫⁻ σ, G σ ∂ν.toMeasure = ∫⁻ σ, ∫⁻ ξ, ENNReal.ofReal
      (Real.exp (exponent β e H A (fillRegion A σ ξ)) / windowMass β e H A σ) *
        G (fillRegion A σ ξ) ∂reference N A ∂ν.toMeasure := by
  have hm := measurable_event_of_continuous (continuous_fieldLaw β e H A)
  have he : mixture (fieldLaw β e H A) hm ν = ν := by
    apply ext_of_observe
    intro S F
    rw [integral_mixture hm ν (observe F).continuous, fieldGibbs_iff.mp hν A S F]
    simp only [integral_fieldLaw]
  conv_lhs => rw [← he]
  have h1 := Measure.lintegral_bind (m := ν.toMeasure) (μ := fun σ => (fieldLaw β e H A σ).toMeasure)
    (f := G) (Measure.measurable_of_measurable_coe _ hm).aemeasurable hG.aemeasurable
  refine h1.trans (lintegral_congr fun σ => ?_)
  rw [fieldLaw_eq, lintegral_map hG (continuous_fill A σ).measurable, lintegral_tilted]
  rfl

/-- Folding the spins of a window averages over independent uniform angles. -/
theorem lintegral_fold (E : Axes N) (A : Finset Site) {G : Pattern N A → ℝ≥0∞}
    (hG : Measurable G) : ∫⁻ ξ, G (fun i => E.fold (ξ i)) ∂reference N A =
      ∫⁻ ξ, ∫⁻ t, G (E.points ξ t) ∂Mark.angles ↥A ∂reference N A := by
  have h1 : Measurable fun (ξ : Pattern N A) i => E.fold (ξ i) :=
    (continuous_pi fun i => E.continuous_fold.comp (continuous_apply i)).measurable
  have h2 : Measurable fun x : Pattern N A × (↥A → ℝ) => E.points x.1 x.2 :=
    E.continuous_points.measurable
  have h : (reference N A).map (fun ξ i => E.fold (ξ i)) =
      ((reference N A).prod (Mark.angles ↥A)).map fun x => E.points x.1 x.2 := by
    have := Measure.isFiniteMeasure_map (reference N A) fun ξ i => E.fold (ξ i)
    have := Measure.isFiniteMeasure_map ((reference N A).prod (Mark.angles ↥A))
      fun x => E.points x.1 x.2
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_
    rw [integral_map h1.aemeasurable F.continuous.aestronglyMeasurable,
      integral_map h2.aemeasurable F.continuous.aestronglyMeasurable]
    have hi : Integrable (fun x : Pattern N A × (↥A → ℝ) => F (E.points x.1 x.2))
        ((reference N A).prod (Mark.angles ↥A)) :=
      Integrable.of_bound (F.continuous.comp E.continuous_points).aestronglyMeasurable ‖F‖
        (ae_of_all _ fun x => F.norm_coe_le_norm _)
    rw [integral_prod _ hi]
    exact E.integral_fold_sites F.continuous
  rw [← lintegral_map hG h1, h, lintegral_map hG h2]
  exact lintegral_prod _ (hG.comp h2).aemeasurable

/-- Forgetting the signs commutes with filling a window. -/
theorem cover_fill (E : Axes N) (σ : SpinConfiguration N) (ξ : Pattern N A) :
    cover E (fillRegion A σ ξ) = fillRegion A (cover E σ) fun i => E.fold (ξ i) := by
  funext x
  by_cases hx : x ∈ A
  · simp only [cover, fillRegion, dite_eq_left hx]
  · simp only [cover, fillRegion, dite_eq_right hx]

theorem fill_points (E : Axes N) (η : SpinConfiguration N) (ξ : Pattern N A) (t : ↥A → ℝ) :
    fillRegion A η (E.points ξ t) = place E t (fillRegion A η ξ) := by
  funext x
  by_cases hx : x ∈ A
  · rw [place_in hx]
    simp only [fillRegion, dite_eq_left hx, Axes.points]
  · rw [place_out hx]
    simp only [fillRegion, dite_eq_right hx]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local
end
