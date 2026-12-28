module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pattern.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Endpoints
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pin.Swap
import Mathlib.Tactic.Ring

/-! The exterior kernel for two separated sets only reads the two boundaries.
Reinserting their internal weights and integrating the two angle tables
recovers the joint expectation in the original graph. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Factor
open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist
open Stress.Fixed.Gap.Arm.Uncolored
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {S T B D : Finset V} {x y : E → V} {J : E → ℝ}

omit [Fintype V] [Fintype E] in
private theorem restrict (h : Boundary S x y J B) (T : Finset V) :
    Boundary S x y (outside T x y J) B := by
  intro e he
  apply h e
  intro hz
  exact he (by simp [outside,hz])

theorem boundary (hd : Disjoint S T) (hs : Affinity.Separate S T x y J)
    (hB : Boundary S x y J B) (hD : Boundary T x y J D)
    (a b c d : V → Circle) (ha : ∀ i ∈ B, a i = c i) (hb : ∀ i ∈ D, b i = d i) :
    joint S T (graphWeight x y (outside (S ∪ T) x y J)) a b =
      joint S T (graphWeight x y (outside (S ∪ T) x y J)) c d := by
  have ht : Affinity.Separate T S x y J := fun e h => (hs e h).symm
  rw [← Pin.outside_union hs, joint_comm hd, (restrict hD S).pair hb,
    joint_comm hd.symm, Pin.outside_union hs, Finset.union_comm S T,
    ← Pin.outside_union ht, (restrict hB T).pair ha]

omit [Fintype V] [Fintype E] in
private theorem unchanged (hd : Disjoint S T) :
    inside T x y (outside S x y J) = inside T x y J := by
  funext e
  by_cases h : x e ∈ T ∧ y e ∈ T
  · simp [inside,outside,h,Finset.disjoint_left.mp hd.symm h.1]
  simp [inside,h]

theorem split (hd : Disjoint S T) (hs : Affinity.Separate S T x y J) (a b : V → Circle) :
    joint S T (graphWeight x y J) a b =
      graphWeight x y (inside S x y J) a * (graphWeight x y (inside T x y J) b *
        joint S T (graphWeight x y (outside (S ∪ T) x y J)) a b) := by
  rw [joint_split S x y J, joint_comm hd, joint_split T, joint_comm hd.symm,
    unchanged hd, Pin.outside_union hs]

theorem integrate (hd : Disjoint S T) (hs : Affinity.Separate S T x y J)
    {F G : (V → Circle) → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hf : ∀ z w, (∀ i ∈ S, z i = w i) → F z = F w)
    (hg : ∀ z w, (∀ i ∈ T, z i = w i) → G z = G w) :
    (∫ a, ∫ b, (F a * graphWeight x y (inside S x y J) a) *
      (G b * graphWeight x y (inside T x y J) b) *
      joint S T (graphWeight x y (outside (S ∪ T) x y J)) a b
          ∂XY.product V ∂XY.product V) =
      ∫ z, (F z * G z) * graphWeight x y J z ∂XY.product V := by
  have hw := continuous_graphWeight x y J
  refine Eq.trans ?_ ((integral_pinned S (hG.fun_mul hw) hF hf).trans ?_)
  · refine integral_congr_ae (.of_forall fun a => ?_)
    dsimp only
    rw [pinned_integral_mul hd hw hG hg, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun b => ?_)
    change _ = F a * (G b * joint S T (graphWeight x y J) a b)
    rw [split hd hs]
    ring
  exact integral_congr_ae (.of_forall fun z => (mul_assoc _ _ _).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Factor
