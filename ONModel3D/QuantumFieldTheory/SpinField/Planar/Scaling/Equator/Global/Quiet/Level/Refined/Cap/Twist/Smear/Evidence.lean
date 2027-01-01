module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Smear.Cut

/-! Finite interval data for two testing vectors. Only the central truncated orbit is compared directly across the two spaces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Smear

open Filter MeasureTheory Set
open Complex (I)
open Real (exp)
open scoped Topology Real ComplexConjugate

variable {n : ℕ} {z w : ℂ} {s t L : ℝ}
open UniqueCFT.Modular
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : StandardSubspace H} {x y v : H}

structure Evidence (S : StandardSubspace H) (v : H) (n : ℕ) (z : ℂ)
    (L A B : ℝ) (m : ℕ) (ε : ℝ) (a b : ℝ → ℂ) (x y X Y : H) : Prop where
  costX : ‖x‖ ≤ exp (A*L+B) * (1+L)^m
  costY : ‖y‖ ≤ exp (A*L+B) * (1+L)^m
  central : ‖⟪cut S n z L v,x⟫_ℂ - ⟪cut S n z L v,y⟫_ℂ‖ ≤ ε
  shiftX : ‖cut S n z L v - cut S n (z+height) L X‖ ≤ exp (-(L^2)/8)
  shiftY : ‖cut S n z L v - cut S n (z-height) L Y‖ ≤ exp (-(L^2)/8)
  inner : ∀ t ∈ Icc (-L) L, ‖⟪unitary S (-t) X,x⟫_ℂ - b t‖ ≤ ε
  outer : ∀ t ∈ Icc (-L) L, ‖⟪unitary S (-t) Y,y⟫_ℂ - a t‖ ≤ ε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Smear
end
