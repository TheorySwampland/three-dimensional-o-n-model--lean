module

public import ONModel3D.StatisticalMechanics.Cylinder.Frame.Normal
public import ONModel3D.StatisticalMechanics.Cylinder.Stationary.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Definition

/-! The angular overlap at half the cylinder time and the two physical
inputs on the layer mean. The width filter is restricted to even widths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Angular

open MeasureTheory Filter
open Direction (layerMean)
open Cylinder.Frame (normal)
open Shape (widths d)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ μ : ℝ} {R j m : ℕ}

def time (L : ℕ+) (R : ℕ) : ℕ := R * L.val / 2

def kappa (L : ℕ+) (ρ : ℝ) (R : ℕ) := 2 * ρ * L.val / R

def step (L : ℕ+) := Nat.sqrt L.val

def gap (N L : ℕ+) (β : ℝ) (j : ℕ) :=
  ∫ z, ‖layerMean z.1 - layerMean z.2‖^2 ∂Stationary.pair N L β j

def test (N L : ℕ+) (β ρ : ℝ) (R : ℕ) :=
  ∫ z, Real.exp (kappa L ρ R * (⟪(normal z.1).val, (normal z.2).val⟫_ℝ - 1))
    ∂Stationary.pair N L β (time L R)

structure Input (N : ℕ+) (β ρ μ : ℝ) : Prop where
  radius : Tendsto (fun L => ∫ s, (‖layerMean s‖ - μ)^2 ∂Stationary.law N L β) widths (𝓝 0)
  increment : ∀ ε : ℝ, 0 < ε → ∀ᶠ L in widths,
    (L.val : ℝ)^2 / step L * gap N L β (step L) ≤ ((N.val : ℝ)-1) * μ^2 / ρ + ε

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Angular
end
