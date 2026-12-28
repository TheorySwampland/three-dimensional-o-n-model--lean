module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Suffix.Definition

/-! Uniform ordinary clock estimates at a triple of dyadic
radii. The separation exponent and the outer enlargement are
fixed before the load constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume

open Filter NonGaussian StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.Threshold (Side Cube)
open Scaling.Thermal.Length (X)
open Twist.Row (Fresh ball)
open Twist.Row.Region.Suffix (relative)

def Growth (p C₀ : ℝ) : Prop :=
  ∃ B L : ℕ, 1 ≤ B ∧ 4 ≤ L ∧
    ∀ l ≥ L, ∀ U ≥ (1:ℝ), ∃ C > (0:ℝ), ∃ K₀ ≥ (1:ℝ),
    ∀ i j k : ℕ, i ≤ j → j ≤ k → K₀ ≤ (2:ℝ)^k/2^j →
      (2:ℝ)^i * ((2:ℝ)^k/2^j)^B ≤ (2:ℝ)^k →
      relative i ≤ C₀ * relative j →
      Charge.Regular (X betaChi) p C₀ (2^i) →
      Charge.Regular (X betaChi) p C₀ (2^j) →
      Charge.Regular (X betaChi) p C₀ (2^k) →
      ∀ᶠ P : Side in atTop, ∀ (o : Cube P) (q : Cube P → ℝ), Fresh (ball (l * 2^k) o) q →
        ∀ y ∉ ball (l * 2^k) o, Estimate C U B (2^k) (2^j) o q y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume
end
