module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Project.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Orthogonal.Angle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Reversal

/-! Changing every transverse sign conjugates both angle tables.
The graph weight and the even average are invariant under this change. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Project

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Twist
open Stress.Fixed.Gap.Arm.Uncolored
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

omit [Fintype V] [DecidableEq V] in
theorem orient_flip (f : V → V) (a : V → Circle) (r : V → Bool) :
    orient f a (flip r) = (orient f a r)⁻¹ := by
  funext i
  cases h : r (f i) <;> simp [flip,orient,reflect,h]

private theorem empty_right (S : Finset V) (W : (V → Circle) → ℝ) (a b : V → Circle) :
    joint S ∅ W a b = pinned S W a := by
  rw [joint,Finset.union_empty]
  exact pinned_congr S W fun _ hi => ite_eq_left hi

theorem pin_flip (S : Finset V) (x y : E → V) (J : E → ℝ)
    (f : V → V) (a : V → Circle) (r : V → Bool) :
    pinned S (graphWeight x y J) (orient f a (flip r)) =
      pinned S (graphWeight x y J) (orient f a r) := by
  rw [orient_flip]
  simpa only [empty_right] using Orthogonal.invert S ∅ x y J (orient f a r) 1

theorem even_flip (S T : Finset V) (x y : E → V) (J : E → ℝ)
    (f g : V → V) (a b : V → Circle) (r s : V → Bool) :
    even S T (graphWeight x y J) (orient f a (flip r)) (orient g b (flip s)) =
      even S T (graphWeight x y J) (orient f a r) (orient g b s) := by
  have hn (c : V → Circle) : -c⁻¹ = (-c)⁻¹ := by
    funext i
    apply Circle.ext
    simp
  rw [orient_flip,orient_flip,even_eq,even_eq,hn,Orthogonal.invert,Orthogonal.invert]

theorem one_side (S : Finset V) (x y : E → V) (J : E → ℝ)
    (f : V → V) (a : V → Circle) (i : V) (c : Bool) :
    2 * (∑ r : V → Bool with r i = c, pinned S (graphWeight x y J) (orient f a r)) =
      ∑ r, pinned S (graphWeight x y J) (orient f a r) :=
  half (F := fun r => pinned S (graphWeight x y J) (orient f a r))
    (pin_flip S x y J f a) i c

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Project
end
