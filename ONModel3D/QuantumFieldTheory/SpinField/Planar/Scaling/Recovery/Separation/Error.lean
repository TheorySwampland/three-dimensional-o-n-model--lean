module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Definition
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.L2Space

/-! # The mean absolute conditional covariance -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation

open MeasureTheory Filter

variable {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {ρ : Measure Ω} {X Y : Ω → ℝ}

def error (ρ : Measure Ω) (m : MeasurableSpace Ω) (X Y : Ω → ℝ) : ℝ :=
  letI := m₀
  ∫ ω, |ρ[X * Y | m] ω - ρ[X | m] ω * ρ[Y | m] ω| ∂ρ

theorem error_nonneg : 0 ≤ error ρ m X Y :=
  integral_nonneg fun _ => abs_nonneg _

theorem error_zero (hx : MemLp X 2 ρ) (hy : MemLp Y 2 ρ) (he : error ρ m X Y = 0) :
    ρ[X * Y | m] =ᵐ[ρ] ρ[X | m] * ρ[Y | m] := by
  have hp : Integrable (ρ[X | m] * ρ[Y | m]) ρ :=
    (hx.condExp one_le_two).integrable_mul (hy.condExp one_le_two)
  have hi : Integrable (fun ω => |ρ[X * Y | m] ω - ρ[X | m] ω * ρ[Y | m] ω|) ρ :=
    (integrable_condExp.sub hp).abs
  exact ((integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) hi).mp he).mono
    fun ω hω => sub_eq_zero.mp (abs_eq_zero.mp hω)

theorem error_eq {P Q R : Ω → ℝ}
    (hp : ρ[X | m] =ᵐ[ρ] P) (hq : ρ[Y | m] =ᵐ[ρ] Q) (hr : ρ[X * Y | m] =ᵐ[ρ] R) :
    error ρ m X Y = ∫ ω, |R ω - P ω * Q ω| ∂ρ := by
  refine integral_congr_ae ?_
  filter_upwards [hp,hq,hr] with ω hp' hq' hr'
  rw [hp',hq',hr']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation
end
