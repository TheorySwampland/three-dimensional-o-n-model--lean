module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Sign.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Direction
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Isolation

/-! # Two pinned directions and the conditional Ising expansion -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Sign

open Critical.AxialComparison Construction Construction.WallGate
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open StatisticalMechanics StatisticalMechanics.PhaseDiagram Filter MeasureTheory NonGaussian
open scoped Topology unitInterval

open LayerBridge.Twist Critical.Amplitude

variable {V E : Type} [DecidableEq V] [Fintype E]

def axis (s : Bool) : Circle := if s then 1 else -1

theorem re_axis (s : Bool) : XY.re (axis s) = sign s := by
  cases s <;> simp [XY.re, axis, sign]

theorem im_axis (s : Bool) : XY.im (axis s) = 0 := by
  cases s <;> simp [XY.im, axis]

theorem coords_pinned (S T : Finset V) (l r : Bool) (z : V → Circle) :
    coords (fixAngles (S ∪ T) (fixAngles S (fun _ => axis l) (fun _ => axis r)) z) =
      place S T l r (coords z) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  all_goals
    by_cases hs : i ∈ S
    · simp [coords, fixAngles, place, hs, re_axis, im_axis]
    by_cases ht : i ∈ T <;> simp [coords, fixAngles, place, hs, ht, re_axis, im_axis]

omit [DecidableEq V] in
theorem planar_graph (x y : E → V) (K : E → ℝ) (z : V → Circle) :
    graphWeight x y K z = planarWeight x y K (coords z) := by
  obtain ⟨η, rfl⟩ := (XY.points V).surjective z
  rw [coords_points, planarWeight_inner]
  simp only [XY.inner_eq, graphWeight]
  rfl

variable [Fintype V]

def Z (S T : Finset V) (x y : E → V) (K : E → ℝ) (l r : Bool) : ℝ :=
  joint S T (graphWeight x y K) (fun _ => axis l) (fun _ => axis r)

def sectionWeight (S T : Finset V) (x y : E → V) (K : E → ℝ) (l r : Bool) (u : V → I) :=
  ∑ w, ∑ z, planarWeight x y K (place S T l r (signedPair u w z))

theorem continuous_sectionWeight (S T : Finset V) (x y : E → V) (K : E → ℝ) (l r : Bool) :
    Continuous (sectionWeight S T x y K l r) :=
  continuous_finsetSum _ fun w _ => continuous_finsetSum _ fun z _ =>
    (continuous_placed S T x y K l r).comp (continuous_signedPair w z)

theorem sectionWeight_mean (S T : Finset V) (x y : E → V) (K : E → ℝ) (l r : Bool) :
    mean (sectionWeight S T x y K l r) = signCount V * Z S T x y K l r := by
  let F := fun z => graphWeight x y K
    (fixAngles (S ∪ T) (fixAngles S (fun _ => axis l) (fun _ => axis r)) z)
  have hc : Continuous F :=
    (continuous_graphWeight x y K).comp (continuous_curry _ (continuous_fixAngles (S ∪ T)))
  have he := integral_direction hc
  change mean (sectionWeight S T x y K l r) = signCount V * ∫ z, F z ∂XY.product V
  rw [he]
  simp only [mean, sectionWeight, F, planar_graph, coords_pinned, coords_direction]

theorem Z_flip (S T : Finset V) (x y : E → V) (K : E → ℝ) (l r : Bool) :
    Z S T x y K (!l) (!r) = Z S T x y K l r := by
  have hn (w : Bool) : axis (!w) = (-1) * axis w := by cases w <;> simp [axis]
  have he : fixAngles S (fun _ => axis (!l)) (fun _ => axis (!r)) =
      (fun _ => (-1 : Circle)) * fixAngles S (fun _ => axis l) (fun _ => axis r) := by
    funext i
    by_cases hi : i ∈ S <;> simp [fixAngles, hi, hn]
  rw [Z, Z, joint, joint, he, graphWeight_eq]
  exact pinned_mul_const _ _ _ _ _ fun _ => div_self' _

theorem Z_pos (S T : Finset V) (x y : E → V) (K : E → ℝ) (l r : Bool) :
    0 < Z S T x y K l r :=
  pinned_pos _ (continuous_graphWeight _ _ _) (graphWeight_pos _ _ _) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Sign
end
