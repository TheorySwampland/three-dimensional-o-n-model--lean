module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cut.Definition
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag.Continuous
import ONModel3D.StatisticalMechanics.ExternalField.Mixed.Action

/-! The integrand of the mass of one exterior mark configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Exchange

open ExternalField (Profile action)
open PhaseDiagram.Decay.Radial (rad mem_box_iff)
open FixedCenter.Large.Sign (flip flip_hidden flip_other unit abs_unit)
open ShortArm.Flag (Bond axis)

variable {N : ℕ+} {β : ℝ}

def term (β : ℝ) (a : Fin N) {Λ : Finset Site} (w : Profile N) (B D : Finset Bond)
    (F : Pattern N Λ → ℝ) (σ : Pattern N Λ) :=
  F σ * Flag.weight β B (axis a σ) D * Real.exp (action β Λ w 0 σ)

theorem continuous_term (β : ℝ) (a : Fin N) {Λ : Finset Site} (w : Profile N) (B D : Finset Bond)
    {F : Pattern N Λ → ℝ} (hF : Continuous F) : Continuous (term β a w B D F) :=
  (hF.mul (Flag.continuous_weight_on β a Λ B D)).mul
    (ExternalField.Mixed.continuous_action β Λ w 0).rexp

theorem term_nonneg (hβ : 0 ≤ β) (a : Fin N) {Λ : Finset Site} (w : Profile N) (B D : Finset Bond)
    {F : Pattern N Λ → ℝ} (hF : ∀ σ, 0 ≤ F σ) (σ : Pattern N Λ) :
    0 ≤ term β a w B D F σ :=
  mul_nonneg (mul_nonneg (hF σ) (Flag.weight_nonneg hβ _ _ _)) (Real.exp_pos _).le

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Exchange
end
