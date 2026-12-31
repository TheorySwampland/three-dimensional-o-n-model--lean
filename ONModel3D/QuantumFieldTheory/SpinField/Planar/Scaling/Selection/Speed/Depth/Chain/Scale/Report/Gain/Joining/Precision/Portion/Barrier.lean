module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest.Bound
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! Reduce a conditional expectation on one side of a barrier
to a function of its observed boundary. Products with an unbounded
exterior are permitted whenever the original product is integrable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Portion

open Finset MeasureTheory Forest
open scoped Classical

variable {Ω ι : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
    {U : Type*} [MeasurableSpace U]
    {X : Ω → U} {V H : Ω → ℝ} {f : U → ℝ}

def Barrier (μ : Measure Ω) (m : MeasurableSpace Ω) (X : Ω → U) (V : Ω → ℝ) :=
  μ[V | m] =ᵐ[μ] μ[V | MeasurableSpace.comap X inferInstance]

structure Forecast (μ : Measure Ω) (m : MeasurableSpace Ω) (X : Ω → U)
    (V : Ω → ℝ) (f : U → ℝ) : Prop where
  below : m ≤ m₀
  measurable : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  equal : μ[V | m] =ᵐ[μ] f ∘ X

theorem Barrier.forecast (h : Barrier μ m X V) (hm : m ≤ m₀)
    (hv : 0 ≤ᵐ[μ] V) : ∃ f : U → ℝ, Forecast μ m X V f := by
  have hs : StronglyMeasurable[MeasurableSpace.comap X inferInstance]
      (μ[V | MeasurableSpace.comap X inferInstance]) := stronglyMeasurable_condExp
  obtain ⟨g,hg,he⟩ := hs.exists_eq_measurable_comp
  refine ⟨fun u => max (g u) 0,hm,hg.measurable.max measurable_const,fun _ => le_max_right _ _,?_⟩
  filter_upwards [h,condExp_nonneg (m := m) hv] with ω hw hn
  rw [he] at hw
  change μ[V | m] ω = max ((g ∘ X) ω) 0
  change 0 ≤ μ[V | m] ω at hn
  rw [← hw,max_eq_left hn]

variable [IsFiniteMeasure μ]

theorem Forecast.mean (h : Forecast μ m X V f) :
    Integrable (f ∘ X) μ ∧ value μ (f ∘ X) = value μ V :=
  ⟨integrable_condExp.congr h.equal,(integral_congr_ae h.equal.symm).trans
    (integral_condExp h.below)⟩

theorem Forecast.pair (h : Forecast μ m X V f) (hv : Integrable V μ)
    (hh : Measurable[m] H) (hi : Integrable (H*V) μ) :
    Integrable (H*(f ∘ X)) μ ∧ value μ (H*(f ∘ X)) = value μ (H*V) := by
  have he := (condExp_mul_of_stronglyMeasurable_left hh.stronglyMeasurable hi hv).trans
    ((Filter.EventuallyEq.rfl : H =ᵐ[μ] H).mul h.equal)
  exact ⟨integrable_condExp.congr he,(integral_congr_ae he.symm).trans
    (integral_condExp h.below)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Portion
end
