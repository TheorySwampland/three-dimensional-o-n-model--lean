module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Definition

/-! Count the exceptional high-deficit radii in a final segment
of a large weighted single-root record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Sparse

open Filter NonGaussian StatisticalMechanics.PhaseDiagram
open Scaling.Thermal.Length (X)
open IntegerCharge.Growth.History (count)

def bad (α H ε : ℝ) : Set ℕ :=
  {j | Charge.Regular (X betaChi) (1+α) H (2^j) ∧
    ε ≤ Charge.gap (XY.freeState betaChi) (2^j)}

def Rare (l : ℕ) (δ a : ℝ) (E : Set ℕ) : Prop :=
  ∀ ζ > (0:ℝ), ∀ᶠ s : ℕ in atTop, Record l s δ →
    let n := Nat.log 2 s
    let N := ⌊a * (n:ℝ)⌋₊
    (count E (n-N) n : ℝ) ≤ ζ * N

def QuietInput (l : ℕ) (δ a α : ℝ) : Prop :=
  ∀ H > (0:ℝ), ∀ ε > (0:ℝ), Rare l δ a (bad α H ε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Sparse
