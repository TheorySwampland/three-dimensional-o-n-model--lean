module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Orbit
public import Mathlib.Tactic.Ring

/-! # Simultaneous rotations and reversals at the two ends -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist
open Stress.Fixed.Gap.Arm.Uncolored

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable {S T : Finset V} {x y : E → V} {J : E → ℝ} {L : ℝ} {f g : V → V}

variable {a b : V → Circle}

def spin (w : Circle) (a : V → Circle) : V → Circle := fun i => w * a i

theorem pinned_spin (S : Finset V) (x y : E → V) (J : E → ℝ) (w : Circle)
    (a : V → Circle) :
    pinned S (graphWeight x y J) (spin w a) = pinned S (graphWeight x y J) a := by
  rw [graphWeight_eq]
  exact pinned_mul_const S (edgeCharge x y) J a w (fun _ => div_self' w)

theorem joint_spin (S T : Finset V) (x y : E → V) (J : E → ℝ)
    (w : Circle) (a b : V → Circle) :
    joint S T (graphWeight x y J) (spin w a) (spin w b) =
      joint S T (graphWeight x y J) a b := by
  rw [joint,joint,← pinned_spin (S ∪ T) x y J w (fixAngles S a b)]
  exact congrArg (pinned _ _) (funext fun i => by
    by_cases hi : i ∈ S <;> simp [spin,fixAngles,hi])

omit [Fintype V] [DecidableEq V] in
theorem spin_neg (w : Circle) (a : V → Circle) : spin w (-a) = -spin w a := by
  funext i
  apply Circle.ext
  simp [spin]

omit [Fintype V] [DecidableEq V] in
theorem spin_minus_one (a : V → Circle) : spin (-1) a = -a := by
  funext i
  apply Circle.ext
  simp [spin]

theorem joint_neg (S T : Finset V) (x y : E → V) (J : E → ℝ) (a b : V → Circle) :
    joint S T (graphWeight x y J) (-a) (-b) = joint S T (graphWeight x y J) a b := by
  simpa only [spin_minus_one] using joint_spin S T x y J (-1) a b

theorem joint_neg_left (S T : Finset V) (x y : E → V) (J : E → ℝ) (a b : V → Circle) :
    joint S T (graphWeight x y J) (-a) b = joint S T (graphWeight x y J) a (-b) := by
  simpa only [neg_neg] using joint_neg S T x y J a (-b)

theorem even_eq (S T : Finset V) (W : (V → Circle) → ℝ) (a b : V → Circle) :
    even S T W a b = (joint S T W a b + joint S T W a (-b)) / 2 := rfl

theorem even_pos (S T : Finset V) (x y : E → V) (J : E → ℝ) (a b : V → Circle) :
    0 < even S T (graphWeight x y J) a b := by
  have h := pinned_pos (S ∪ T) (continuous_graphWeight x y J) (graphWeight_pos _ _ _)
  exact div_pos (add_pos (h _) (h _)) zero_lt_two

theorem even_spin (S T : Finset V) (x y : E → V) (J : E → ℝ)
    (w : Circle) (a b : V → Circle) :
    even S T (graphWeight x y J) (spin w a) (spin w b) =
      even S T (graphWeight x y J) a b := by
  rw [even_eq,even_eq,← spin_neg,joint_spin,joint_spin]

theorem even_swap (hd : Disjoint S T) (x y : E → V) (J : E → ℝ) (a b : V → Circle) :
    even S T (graphWeight x y J) a b = even T S (graphWeight x y J) b a := by
  rw [even_eq,even_eq,joint_comm hd,joint_comm hd,joint_neg_left]

theorem even_neg (S T : Finset V) (W : (V → Circle) → ℝ) (a b : V → Circle) :
    even S T W a (-b) = even S T W a b := by
  rw [even_eq,even_eq,neg_neg,add_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity
end
