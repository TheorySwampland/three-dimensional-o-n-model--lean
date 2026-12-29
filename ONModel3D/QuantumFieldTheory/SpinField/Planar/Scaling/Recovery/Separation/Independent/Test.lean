module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Definition
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! Test a conditional product identity on each event of the
separating region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Independent

open MeasureTheory Filter QFTInfra.Foundation
open Strong.Magnetic (Window info info_le record measurable_record evaluate)

variable {μ : FieldLaw 2} {U V W : Set (Point 2)} {X Y : Field 2 → ℝ}

/-- A separating event turns the conditional identity into the ordinary
orthogonality of one centered observation against the other. -/
theorem difference (hx : MemLp X 2 μ.toMeasure) (hy : MemLp Y 2 μ.toMeasure)
    {s : Set (Field 2)} (hs : MeasurableSet[info W] s) :
    (∫ ω, s.indicator (Y - μ.toMeasure[Y | info W]) ω * X ω ∂μ.toMeasure) =
    (∫ ω in s, (X * Y) ω ∂μ.toMeasure) -
      ∫ ω in s, (μ.toMeasure[X | info W] * μ.toMeasure[Y | info W]) ω ∂μ.toMeasure := by
  let Z := μ.toMeasure[Y | info W]
  have hm := info_le W s hs
  have h : (fun ω => s.indicator (Y - Z) ω * X ω) = s.indicator (X * Y - X * Z) := by
    funext ω
    by_cases hω : ω ∈ s
    · simp only [Set.indicator_of_mem hω, Pi.sub_apply, Pi.mul_apply, mul_comm _ (X ω), mul_sub]
    simp only [Set.indicator_of_notMem hω, zero_mul]
  have hi : Integrable (X * Y) μ.toMeasure := hx.integrable_mul hy
  have hj : Integrable (X * Z) μ.toMeasure := hx.integrable_mul (hy.condExp one_le_two)
  have he : μ.toMeasure[X * Z | info W] =ᵐ[μ.toMeasure] μ.toMeasure[X | info W] * Z :=
    condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_condExp hj
      (hx.integrable one_le_two)
  change (∫ ω, s.indicator (Y - Z) ω * X ω ∂μ.toMeasure) = _
  rw [h, integral_indicator hm, integral_sub' hi.integrableOn hj.integrableOn,
    ← setIntegral_condExp (info_le W) hj hs]
  exact congrArg (_ - ·) (integral_congr_ae (ae_restrict_of_ae he))

theorem test_iff (hx : MemLp X 2 μ.toMeasure) (hy : MemLp Y 2 μ.toMeasure) :
    (μ.toMeasure[X * Y | info W] =ᵐ[μ.toMeasure]
        μ.toMeasure[X | info W] * μ.toMeasure[Y | info W]) ↔
      ∀ s : Set (Field 2), MeasurableSet[info W] s →
        (∫ ω, s.indicator (Y - μ.toMeasure[Y | info W]) ω * X ω ∂μ.toMeasure) = 0 := by
  have hi : Integrable (X * Y) μ.toMeasure := hx.integrable_mul hy
  have hj : Integrable (μ.toMeasure[X | info W] * μ.toMeasure[Y | info W]) μ.toMeasure :=
    (hx.condExp one_le_two).integrable_mul (hy.condExp one_le_two)
  constructor
  · intro h s hs
    rw [difference hx hy hs, sub_eq_zero, ← setIntegral_condExp (info_le W) hi hs]
    exact integral_congr_ae (ae_restrict_of_ae h)
  intro h
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (info_le W) hi
    (fun _ _ _ => hj.integrableOn) ?_
    (stronglyMeasurable_condExp.mul stronglyMeasurable_condExp).aestronglyMeasurable
  exact fun s hs _ => (sub_eq_zero.mp ((difference hx hy hs).symm.trans (h s hs))).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Independent
end
