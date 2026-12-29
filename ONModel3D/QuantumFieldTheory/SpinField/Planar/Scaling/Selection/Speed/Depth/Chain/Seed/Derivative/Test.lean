module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Derivative.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Derivative.Weight

/-! Differentiate a real analytic test of finitely many moving
samples, integrating its full directional derivative over the
unchanged spin law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed

open MeasureTheory Filter
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {u v : ℝ → Ω → E} {f : E → ℝ} {t : ℝ}

theorem test_derivative (hf : ∀ x, AnalyticAt ℝ f x)
    (h : ∀ᶠ r in 𝓝 t, ∀ σ, ContinuousAt (Function.uncurry u) (r,σ) ∧
      ContinuousAt (Function.uncurry v) (r,σ) ∧ HasDerivAt (fun s => u s σ) (v r σ) r) :
    HasDerivAt (fun s => ∫ σ, f (u s σ) ∂μ) (∫ σ, fderiv ℝ f (u t σ) (v t σ) ∂μ) t := by
  apply local_derivative (B := fun s σ => fderiv ℝ f (u s σ) (v s σ))
  filter_upwards [h] with r hr
  have hu : Continuous (u r) := by
    refine continuous_iff_continuousAt.mpr fun σ => ?_
    exact (hr σ).1.comp ((continuous_const.prodMk continuous_id).continuousAt)
  refine ⟨(continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt).comp hu,?_⟩
  intro σ
  obtain ⟨ha,hb,hd⟩ := hr σ
  constructor
  · have hx : ContDiffAt ℝ 1 f (u r σ) := (hf _).contDiffAt
    have hF : ContinuousAt (fderiv ℝ f) (Function.uncurry u (r,σ)) :=
      (hx.fderiv_right (m := 0) (by norm_num)).continuousAt
    exact (hF.comp ha).clm_apply hb
  exact (hf _).differentiableAt.hasFDerivAt.comp_hasDerivAt _ hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed
