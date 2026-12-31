module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Shoulder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Register
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Bounds
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Rise

/-! A single exponent and scale threshold serve all terminal cuts of the indicated complexity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal

open Set Real
open Latitude (belt)
open Bow (Bounds Readout Listed)

def Estimate (V : Readout) (t : ℝ × ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (C : ℝ), 1 ≤ C → ∀ ν > (0:ℝ),
    ∃ μ ∈ Ioo (0:ℝ) ν, ∃ D > (0:ℝ), ∃ σ > (0:ℝ), ∃ ε > (0:ℝ),
      ∀ h ∈ Ioc (0:ℝ) ε, ∀ l : ℝ, h^(1-μ) ≤ l →
        ∀ F E : ℝ × ℝ → Set ℂ, Listed t F → Listed t E →
        (∀ θ ∈ belt, Cut n C θ h l (fun r => F (θ,r)) (fun r => E (θ,r))) →
          Bounds (D*h^(1+σ)) (fun z => V z (E z) - V z (F z))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal
end
