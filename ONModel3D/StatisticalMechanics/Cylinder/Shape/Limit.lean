module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Surface
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Shift
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Constant
import Mathlib.Tactic

/-! The full image expression at vanishing mass, for each fixed positive integer aspect ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Filter Real
open scoped Topology

variable {N L : ℕ+} {β ρ p c : ℝ} {r : ℕ}

theorem F_limit (hr : 0 < r) :
    Tendsto (fun t => F r t - (-Real.log t + r * cStar - 2 * Real.log r + B r))
      (𝓝[>] 0) (𝓝 0) := by
  have h := (((surface_limit.sub_const cStar).const_mul (r : ℝ)).sub
    ((constant_limit hr).const_mul 2)).add ((shifted_limit hr).sub_const (B r))
  rw [sub_self, mul_zero, mul_zero, sub_self, sub_self, add_zero] at h
  exact h.congr fun t => by unfold F; ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
