module

public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Selected.Definition

/-! The sign estimate on every even rectangular torus in a fixed range
of aspect ratios. The lower endpoint includes all upper fields used below. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement

open Filter High
open Direction (north)
open Stiffness.Mark (along vectors spinAction)
open scoped InnerProductSpace

def Uniform (N : ℕ+) (β : ℝ) (B : ℕ+) (h₀ : ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → ∀ P : ℕ, ∀ᶠ L in Shape.widths,
    ∀ a b d : ℕ+, Selected.Size B.val L a b d →
    ∀ h : ℝ, (L.val:ℝ)^(-(2:ℝ)) ≤ h → h ≤ h₀ →
    ∀ v : SpinSpace N, ‖v‖ = 1 → (1:ℝ)/2 ≤ ⟪v,(north N).val⟫_ℝ →
    ∀ x y : Torus a b d, (L.val : ℝ)^α ≤ (separation (y-x) : ℝ) →
      let A := High.J β (High.box a b d)
      let H := fun _ : Torus a b d => h • (north N).val
      (L.val : ℝ)^P * LeeYang.mean (spinAction A H) (fun σ =>
        covariance A (along v H) (fun i => |along v (vectors σ) i|) x y) ≤ 1

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement
end
