module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Tail.Projection
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! An exponential bound for conditional variation gives the spatial
tail of the reverse prediction with half of the original exponent. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Tail

open MeasureTheory Stress.Fixed.Gap.Report

variable {Ω U V Y : Type} [MeasurableSpace Ω] [MeasurableSpace U]
    [mV : MeasurableSpace V] [mY : MeasurableSpace Y]
    [StandardBorelSpace U] [StandardBorelSpace V] [Nonempty U] [Nonempty V]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {x : Ω → U} {z : Ω → V} {R : Ω → Y}
    {f : U → ℝ} {B C c : ℝ} {m n : ℕ}

theorem exponential (hx : Measurable x) (hz : Measurable z) (hr : Measurable R)
    (hl : mY.comap R ≤ mV.comap z) (hf : Test f B) (hC : 0 < C)
    (he : error μ x z R ≤ C * (1+(n:ℝ))^2 * Real.exp (-(c*((n:ℝ)-m)))) :
    (∫ a, |(μ[f ∘ x | mV.comap z]) a - (μ[f ∘ x | mY.comap R]) a|^2 ∂μ) ≤
      (Real.sqrt (2*C) * (1+(n:ℝ)) * Real.exp (-(c/2*((n:ℝ)-m))) * B)^2 := by
  refine (projection hx hz hr hl hf).trans
    ((mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 * B^2)).trans_eq ?_)
  rw [show -(c*((n:ℝ)-m)) = -(c/2*((n:ℝ)-m)) + -(c/2*((n:ℝ)-m)) by ring,
    Real.exp_add,mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Tail
