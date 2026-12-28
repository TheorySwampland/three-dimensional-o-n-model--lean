module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Hit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Window.Control

/-! Split the ordinary endpoints at a single inner charge record.
The outer charge is still its historical envelope. This formulation
can be used before any comparison between the two charges is known. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split

open Filter StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Qualification (amplitude)
open NonGaussian.NearLeg (width)

/-- Only the inner endpoint carries a charge regularity hypothesis. -/
def AtRecord (D ρ : ℝ) : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∀ a A : ℝ, 0 < a → ∃ᶠ B : ℕ in atTop,
    ∃ (J : ℕ) (U : ℝ), 0 < U ∧ ∀ β ∈ Set.Icc (betaChi / 2) betaChi, ∀ i j : ℕ,
      i + J ≤ j → (2:ℝ)^j * m β ≤ D →
        NonGaussian.Charge.Regular (amplitude (XY.freeState β)) (-ρ) C (2^i) →
        ∀ z, ∀ e ∈ ends a A j z, splitPair β (B*2^i) z e * relative β i ≤
          U * g β j * width (XY.freeState β) ρ j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split
