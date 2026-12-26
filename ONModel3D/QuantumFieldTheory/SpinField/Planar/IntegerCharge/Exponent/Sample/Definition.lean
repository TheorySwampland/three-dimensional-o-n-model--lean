module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample.Setup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Gap.Setup

/-! Uniform two-width estimates. Choose the continuum tests first,
then both widths, and only afterwards the threshold in the outer
dyadic index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample

open Critical NonGaussian Scaling Scaling.Collision Split Triple Filter QFTInfra.Foundation
open Fusion (Slope)
open scoped Topology

def Price (ν : State) (i k j : ℕ) :=
  (rate ν j / rate ν i) * (rate ν j / rate ν k)

def Value (μ : FieldLaw 2) (X Y : Point 2) (f g : Fin 2 → RealTest) (u v : Spacing) :=
  (fourPoint μ (localize f X u) (localize g Y v)).re

def Estimates (ν : State) (μ : FieldLaw 2) (ρ : Slope) (H : ℝ) : Prop :=
  ∀ X Y : Point 2, Critical.Interaction.radius (X-Y) = 1 → ∀ f g : Fin 2 → RealTest,
    (∀ i, IsProbabilityTest (f i)) → (∀ i, IsProbabilityTest (g i)) →
    ∃ (D c C : ℝ) (M : ℕ), 1 ≤ D ∧ 0 < c ∧ 0 < C ∧
      ∀ m n : ℕ, M ≤ m → M ≤ n → ∀ u v : Spacing, Width D m u → Width D n v →
        ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 (Value μ X Y f g u v)) ∧
          ∀ᶠ j : ℕ in atTop, a j ≤ C * Price ν (j-m) (j-n) j ∧
            (Record ρ ν H (j-m) → Record ρ ν H (j-n) →
              c * Price ν (j-m) (j-n) j ≤ a j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample
end
