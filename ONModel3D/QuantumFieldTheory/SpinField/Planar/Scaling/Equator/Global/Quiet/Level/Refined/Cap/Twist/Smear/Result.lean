module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Smear.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Smear.Shift

/-! The two normalized preparations approximate the same truncated
Gaussian orbit. The threshold is independent of the particular pair
of test vectors. -/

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

open Refined.Quarter (along)

theorem result (S : StandardSubspace H) (hn : 0 < n) (z : ℂ) (v : H) :
    ∀ᶠ L : ℝ in atTop, ∀ x ∈ S.toClosedSubmodule, ∀ y ∈ S.symplComp.toClosedSubmodule,
      ‖x‖ ≤ exp (L^2/4) → ‖y‖ ≤ exp (L^2/4) →
      ‖along S x (π/2)-v‖ ≤ exp (-(L^2)) → ‖along S.symplComp y (π/2)-v‖ ≤ exp (-(L^2)) →
        ‖cut S n z L v - cut S n (z+height) L x‖ ≤ exp (-(L^2)/8) ∧
        ‖cut S n z L v - cut S n (z-height) L y‖ ≤ exp (-(L^2)/8) := by
  filter_upwards [absorb (budget n z * (‖v‖+2))] with L h x hx y hy h₁ h₂ h₃ h₄
  exact ⟨(approximation h.1 (.inr (.inl rfl)) (inner_shift hx hn z) h₁ h₃).trans h.2,
    (approximation h.1 (.inr (.inr rfl)) (outer_shift hy hn z) h₂ h₄).trans h.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Smear
end
