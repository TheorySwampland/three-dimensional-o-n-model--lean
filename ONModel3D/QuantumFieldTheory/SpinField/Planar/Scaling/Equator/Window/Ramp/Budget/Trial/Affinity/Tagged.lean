module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Tagged.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Tagged.Integral
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Tagged.Weight

/-! Transfer the comparison with two fixed representative signs to
the actual angular laws of the two records. Tables incompatible with
either record have zero weight. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Tagged

open StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist MeasureTheory
open Stress.Fixed.Gap.Arm.Uncolored

theorem bound {δ : ℝ} (h : Control δ) : Recovery.Bound δ := by
  intro V E _ _ _ S T I O x y J f g i j U R F hd hs hJ hI hO hst hts hc hc'
    hU hR hi hj hF hn h₁ h₂ z
  let W := graphWeight x y J
  let Z := ∫ w, W w ∂XY.product V
  have hW : Continuous W := continuous_graphWeight x y J
  refine integrate f g i j (continuous_together S T hW hU.continuous hR.continuous hF z)
    (continuous_apart S T hW hU.continuous hR.continuous hF) (Z := Z) (D := 64*δ^2) ?_
  rintro ⟨a,b⟩
  let c := weight S T x y J U R F a b
  let P := ∑ r ∈ signs i, ∑ s ∈ signs j,
    Affinity.even S T (graphWeight x y (outside (S ∪ T) x y J))
      (flip f r a) (spin z (flip g s b))
  let Q := (∑ r ∈ signs i, pinned S (graphWeight x y (outside S x y J)) (flip f r a)) *
    (∑ s ∈ signs j, pinned T (graphWeight x y (outside T x y J)) (flip g s b))
  have hp : total f g i j (together S T W U R F z) (a,b) = c * P := by
    unfold total P W
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s ht => ?_
    rw [together_eq hd hs, invariant hU hR h₁ h₂ a b
      (Finset.mem_filter.mp hr).2 (Finset.mem_filter.mp ht).2]
  have hq : total f g i j (apart S T W U R F) (a,b) = c * Q := by
    unfold total Q W
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s ht => ?_
    rw [apart_eq, invariant hU hR h₁ h₂ a b
      (Finset.mem_filter.mp hr).2 (Finset.mem_filter.mp ht).2]
  have hpos : 0 ≤ c := mul_nonneg
    (mul_nonneg (mul_nonneg (hU.nonneg a) (graphWeight_pos ..).le)
      (mul_nonneg (hR.nonneg b) (graphWeight_pos ..).le)) (hn a b)
  rw [hp,hq,mul_assoc c,← mul_sub,abs_mul,abs_of_nonneg hpos,mul_left_comm (64 * δ^2)]
  by_cases hu : U a = 0
  · simp [c,weight,hu]
  by_cases hr : R b = 0
  · simp [c,weight,hr]
  exact mul_le_mul_of_nonneg_left
    (h hd hs hJ hI hO hst hts hc hc' hU.maps hR.maps hi hj a b
      (hU.compatible a hu) (hR.compatible b hr) z) hpos

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Tagged
