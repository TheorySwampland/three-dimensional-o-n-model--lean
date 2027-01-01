module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Parallel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Take coefficients on the whole array and use the
common exponential bound to obtain a positive radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar

open Filter
open scoped Topology


variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

open scoped NNReal ENNReal
open Acceleration.Bundle (Sheet get repeatAlong)
variable {ι : Type} {B C : ℝ} {n : ℕ} {i : ι}

variable (p : ι → FormalMultilinearSeries ℝ (ℝ × E) F) (hB : 0 < B) (hC : 0 < C)
    (hp : ∀ i n, ‖p i n‖ ≤ C * B^n)


def focusTerm (i : ι) (n : ℕ) : (ℝ × Sheet ι E) [×n]→L[ℝ] F :=
  (p i n).compContinuousLinearMap (fun _ => focus E i)

include hp in
theorem focusTerm_bound (i : ι) (n : ℕ) : ‖focusTerm p i n‖ ≤ C * B^n := by
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  exact (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀
    (fun _ _ => norm_nonneg _) (fun _ _ => focus_norm _))).trans (hp i n)

def coefficients : FormalMultilinearSeries ℝ (ℝ × Sheet ι E) (Sheet ι F) :=
  fun n => Bundle.multi (F := fun _ => F) (fun i => focusTerm p i n)
    (mul_nonneg hC.le (pow_nonneg hB.le n)) (fun i => focusTerm_bound p hp i n)

theorem coefficients_apply (i : ι) (n : ℕ) (x : ℝ × Sheet ι E) :
    coefficients p hB hC hp n (fun _ => x) i = p i n (fun _ => focus E i x) := rfl

theorem coefficients_norm (n : ℕ) : ‖coefficients p hB hC hp n‖ ≤ C * B^n :=
  Bundle.norm_multi _ _ _

theorem coefficients_radius : 0 < (coefficients p hB hC hp).radius := by
  let r : ℝ≥0 := ⟨B⁻¹,(inv_pos.mpr hB).le⟩
  have hr : 0 < r := inv_pos.mpr hB
  refine (ENNReal.coe_pos.mpr hr).trans_le
    ((coefficients p hB hC hp).le_radius_of_bound C fun n => ?_)
  refine (mul_le_mul_of_nonneg_right (coefficients_norm p hB hC hp n)
    (by positivity : 0 ≤ (r:ℝ)^n)).trans_eq ?_
  rw [mul_assoc,← mul_pow,show (r:ℝ) = B⁻¹ by rfl,mul_inv_cancel₀ hB.ne',one_pow,mul_one]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar
end
