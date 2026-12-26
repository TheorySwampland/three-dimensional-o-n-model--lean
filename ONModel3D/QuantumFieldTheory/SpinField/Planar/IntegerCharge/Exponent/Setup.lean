module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Definition

/-! Fix the full-mesh field in the complex unit and record two
different types of errors in a logarithmic slope. A bounded error
on each fixed interval length does not require a common threshold
over all lengths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent

open Critical Critical.Interaction NonGaussian Scaling Scaling.Collision Filter QFTInfra.Foundation
open Growth.History (density charge)

structure Magnetic (ν : State) (S : LatticeFamily) (z : UnitFn) (μ : FieldLaw 2)
    (Δ : ℝ) : Prop extends Input ν S z μ Δ where
  grid : GridLimit ν z (powerKernel Δ)
  unit : UnitCovariance μ Δ
  small : Δ < 3 / 4

def ChargeFloor (ν : State) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ j : ℕ in atTop, -(3 / 2 + ε) * j ≤ charge ν j

namespace Log

def excess (ν : State) (i : ℕ) := density ν i - charge ν i

def Approx (u : ℕ → ℝ) (p : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ i j : ℕ, i ≤ j →
    |u j - u i - p * ((j : ℝ) - i)| ≤ C + ε * ((j : ℝ) - i)

def Fixed (u : ℕ → ℝ) (p : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, ∀ᶠ i : ℕ in atTop, |u (i+m) - u i - p * m| ≤ C

def Profile (u : ℕ → ℝ) : Prop :=
  ∃ (C : ℝ) (l : ℕ), 0 ≤ C ∧ ∀ m : ℕ, l ≤ m → ∃ s : ℝ, ∀ᶠ i : ℕ in atTop,
    |u (i+m) - u i - s| ≤ C

end Log

/-- Bounds on the four-point function alone. The two widths and the
four shapes are independent. -/
def FourBounds (μ : FieldLaw 2) (α : ℝ) : Prop :=
  ∀ x y : Point 2, Critical.Interaction.radius (x - y) = 1 → ∀ f g : Fin 2 → RealTest,
    (∀ i, IsProbabilityTest (f i)) → (∀ i, IsProbabilityTest (g i)) →
    ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧
      ∀ u v : Spacing, u.val ≤ δ → v.val ≤ δ →
        let M := fourPoint μ (localize f x u) (localize g y v)
        let scale := (u.val * v.val) ^ α
        M.im = 0 ∧ c * scale ≤ M.re ∧ M.re ≤ C * scale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent
end
