module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Sample

/-! A tilt depending on the private record gives a quotient of
two finite sums over the original record distribution. The same
denominator is used for every tested layer and every cylinder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision

open MeasureTheory StatisticalMechanics
open scoped Classical
open Shield.Raw (marginal)

variable {B U : Type} [Fintype B] [Fintype U] {m : ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} (a : Growth.Private.Volume ν B U m)
    (d : a.State → ℝ) (hd : ∀ x, a.tilt.factor x = d x.2)

def denominator := ∑ w, marginal a.base w * d w

include hd in
theorem denominator_pos : 0 < denominator a d := by
  rw [denominator,← (Shield.Raw.display a.base).law d]
  simp_rw [← hd]
  exact a.tilt.mean_pos a.base

include hd in
theorem sample_ratio (i : ℕ) (S : Finset Site) (g : (↥S → B) → ℝ) :
    sample a.experiment i S g =
      (∑ w, marginal a.base w * (d w * g (S.restrict (a.observe i w)))) / denominator a d := by
  rw [sample_eq,a.tilt.law,integral_tilted]
  simp only [Real.exp_log (a.tilt.positive _),smul_eq_mul,div_mul_eq_mul_div,integral_div]
  simp only [hd]
  rw [denominator,← (Shield.Raw.display a.base).law d,
    ← (Shield.Raw.display a.base).law (fun w => d w * g (S.restrict (a.observe i w)))]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision
end
