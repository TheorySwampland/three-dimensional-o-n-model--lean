module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Weighed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm.Marked
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Project.Angle
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Project.Value
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.StripAngle
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Price
import Mathlib.Tactic.Ring

/-! Fixing a representative sign at each end costs a single mixed
moment. The arbitrary rotation is applied after the signs are fixed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Project

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Twist
open Stress.Fixed.Gap.Arm.Uncolored
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)

theorem project {δ : ℝ} (hδ : 0 ≤ δ) (hu : δ ≤ 1/16) (h : Weighed δ) : Arm.Marked δ := by
  intro V E _ _ _ S T x y J f g i j hd hs hJ hor hor' hc hc' hf hg hi hj a b z c d
  obtain ⟨⟨h₁,h₂⟩,hm⟩ := h hd hs hJ hor hor' hc hc' hf hg hi hj a b
  let D := outside (S ∪ T) x y J
  let F (r s : V → Bool) := even S T (graphWeight x y D) (orient f a r) (orient g b s)
  have ht : Rotation S T (graphWeight x y D) (δ^2) := strip_angle hd hs hor.rotate
  have hq := mul_pos (side_pos S x y J f a) (side_pos T x y J g b)
  have hz := total_pos (continuous_graphWeight x y J) (graphWeight_pos _ _ _)
  let U := ∑ r : V → Bool with r i = c, ∑ s : V → Bool with s j = d, F r s
  have he : |4*U - (∑ r, ∑ s, F r s)| ≤ δ^2 * (∑ r, ∑ s, F r s) := by
    have hcd : |sign c * sign d| = 1 := by cases c <;> cases d <;> simp [sign]
    unfold U
    rw [Project.quarter (F := F) (even_flip S T x y D f g a b) i j c d,
      add_sub_cancel_left,abs_mul,hcd,one_mul]
    exact hm
  refine value hδ hu hz.le hq.le h₁ h₂ he ?_ ?_ ?_
  · unfold side
    rw [← Project.one_side S x y (outside S x y J) f a i c,
      ← Project.one_side T x y (outside T x y J) g b j d]
    ring
  · simp only [U,F,Finset.mul_sum]
    exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => ht _ _ z
  simp only [U,F,Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => ?_
  simpa only [spin_one] using ht.compare (orient f a r) (orient g b s) 1 z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Project
