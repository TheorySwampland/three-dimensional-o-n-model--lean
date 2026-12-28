module

public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Comparison of a joint record against a product of two readings
integrated over independent angle tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Aggregate

open MeasureTheory

variable {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω] [CompactSpace Ω]
    [SecondCountableTopology Ω] [BorelSpace Ω]

theorem pair (π : Measure Ω) [IsFiniteMeasure π] {D : ℝ}
    {f u g v : Ω → ℝ} {p : Ω → Ω → ℝ}
    (hf : Continuous f) (hu : Continuous u) (hg : Continuous g) (hv : Continuous v)
    (hp : Continuous p.uncurry) (h : ∀ a b, |p a b - f a * g b| ≤ D * u a * v b) :
    |(∫ a, ∫ b, p a b ∂π ∂π) - (∫ a, f a ∂π) * (∫ b, g b ∂π)| ≤
      D * (∫ a, u a ∂π) * (∫ b, v b ∂π) := by
  have hi := hp.integrable_of_hasCompactSupport (μ := π.prod π) (.of_compactSpace _)
  have hj : Continuous fun z : Ω × Ω => f z.1 * g z.2 :=
    (hf.comp continuous_fst).mul (hg.comp continuous_snd)
  have hk : Continuous fun z : Ω × Ω => D * u z.1 * v z.2 :=
    (continuous_const.mul (hu.comp continuous_fst)).mul (hv.comp continuous_snd)
  have he : (∫ a, ∫ b, p a b ∂π ∂π) = ∫ z, p.uncurry z ∂π.prod π :=
    (integral_prod p.uncurry hi).symm
  rw [he, ← integral_prod_mul f g, ← integral_sub hi
    (hj.integrable_of_hasCompactSupport (.of_compactSpace _)), ← integral_const_mul D,
    ← integral_prod_mul (fun a => D * u a) v]
  exact abs_integral_le_integral_abs.trans (integral_mono
    ((hp.sub hj).abs.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hk.integrable_of_hasCompactSupport (.of_compactSpace _)) fun z => h z.1 z.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Aggregate
end
