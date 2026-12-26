module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Prism

/-! Bound the averaged field likelihood by radial errors at its two endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Bias

open MeasureTheory PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Activation (total fieldLaw fieldFactor fieldFactor_pos)
open Shape (Phi Phi_pos radialError)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {T : Type} [AddCommGroup T] [Fintype T]
  {β h m ρ C : ℝ} {F : PeriodicConfig N T → ℝ}

/-- Density after the direction of the small homogeneous field is averaged out. -/
def weight (N : ℕ+) (β : ℝ) (q : Site →+ T) (h : ℝ) (σ : PeriodicConfig N T) :=
  Phi N (h * Fintype.card T * ‖torusMean σ‖) / fieldFactor β q (0 : Fin N) h

theorem continuous_weight (N : ℕ+) (β : ℝ) (q : Site →+ T) (h : ℝ) :
    Continuous (weight N β q h) :=
  ((Shape.continuous_Phi N).comp
    (continuous_const.mul (continuous_torusMean N T).norm)).div_const _

theorem integral_weight (N : ℕ+) (β : ℝ) (q : Site →+ T) (h : ℝ) :
    (∫ σ, weight N β q h σ ∂(torusLaw N β q).toMeasure) = 1 := by
  unfold weight
  rw [integral_div, ← Shape.factor_radial N β q h, div_self (fieldFactor_pos _ _ _ _).ne']

theorem one_sub (β : ℝ) (q : Site →+ T) (h : ℝ) (hm : 0 < m)
    (σ : PeriodicConfig N T) :
    1 - weight N β q h σ ≤ |h * Fintype.card T| / m *
      (radialError (fieldLaw β q (0 : Fin N) h).toMeasure m +
        |‖torusMean σ‖^2 - m^2|) := by
  let H := h * Fintype.card T
  have h₁ := Shape.field_upper N β q h hm
  have hl := Shape.log_Phi_le N (H*m) (H * ‖torusMean σ‖)
  rw [abs_sub_comm] at hl
  have h₂ := hl.trans (Shape.radial_difference hm H (norm_nonneg _))
  have h₃ := Shape.log_tangent (Phi_pos N (H * ‖torusMean σ‖))
    (fieldFactor_pos β q (0 : Fin N) h)
  unfold weight
  dsimp only [H] at h₂ h₃
  rw [mul_add]
  linarith only [h₁, h₂, h₃]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Bias
end
