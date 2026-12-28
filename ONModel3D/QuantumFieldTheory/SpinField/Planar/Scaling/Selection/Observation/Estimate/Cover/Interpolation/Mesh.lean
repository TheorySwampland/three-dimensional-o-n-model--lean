module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Interpolation.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Interpolation.Blur
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Normalizing the potential by the physical mesh makes both
the size and the first increment cost a squared physical radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation

open Critical Filter Finset QFTInfra.Foundation
open Ward.Detector (point)
open scoped Topology ContDiff

open Ward.Stream (physical soft)
open Ward.Cubic (Regular)
open Ward.Blur (triple)
open Equator.Trace.Source.Local (blur_mul)
open Equator.Trace.Difference (Tensor)

variable {b : Spacing} {M : ℕ} {k : ℝ} {F : Tensor} {i j : Fin 3}

theorem physical_soft (b : Spacing) (F : Tensor) (r : ℕ) (i j : Fin 3) :
    physical b (soft r F) i j = triple r (physical b F i j) := by
  change (fun y => 2*b.val * triple r (F i j) y) =
    triple r (fun y => 2*b.val * F i j y)
  simp only [triple,blur_mul]

theorem Input.regular (hf : Input b M k (F i j)) (hk : 0 ≤ k)
    (hm : 1 ≤ b.val * M) (r : ℕ) :
    Regular b (2*k*(b.val*M)^2 * (1+12/(b.val*(2*(r:ℝ)+1)))^3) 4
      (physical b (soft r F) i j) := by
  have hb : 0 < b.val := b.property
  rw [physical_soft]
  refine Interpolation.regular r ?_ ?_
  · intro y
    rw [physical,abs_mul,abs_of_pos (by positivity : 0 < 2*b.val)]
    exact (mul_le_mul_of_nonneg_left (hf.size y) (by positivity)).trans_eq (by ring)
  intro y v hv
  rw [physical,physical,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 2*b.val)]
  refine (mul_le_mul_of_nonneg_left (hf.step y v hv) (by positivity)).trans ?_
  have he : b.val*M ≤ (b.val*M)^2 := le_self_pow₀ hm (by norm_num)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hk)
    (by positivity : 0 ≤ 2*b.val)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation
end
