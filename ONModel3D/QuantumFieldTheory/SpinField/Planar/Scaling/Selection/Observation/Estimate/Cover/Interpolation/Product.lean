module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Interpolation.Patch
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Data.Nat.Choose.Sum

/-! In the Leibniz expansion, each inverse power of the spacing
from a derivative of the weight cancels against the corresponding
power in the difference of two local polynomials. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation

open Critical Filter Finset QFTInfra.Foundation
open Ward.Detector (point)
open scoped Topology ContDiff

variable {a : Spacing} {B D : ℝ} {d k i : ℕ} {p : Point 2} {z : Site}
    {f : Point 2 → ℝ}

theorem cancellation (ha : a.val ≤ 1) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hk : k ≤ d) (hi : i ≤ k) :
    ((k.choose i:ℝ) * (B / a.val^i)) * (D * a.val^(d-(k-i))) ≤
      (k.choose i:ℝ) * (B*D) := by
  have hp : 0 < a.val := a.property
  have hu : a.val^(d-(k-i)) ≤ a.val^i :=
    pow_le_pow_of_le_one hp.le ha (by omega)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hD)
    (by positivity : 0 ≤ (k.choose i:ℝ) * (B/a.val^i))).trans_eq ?_
  rw [mul_assoc,mul_comm D,← mul_assoc (B / a.val^i),div_mul_cancel₀ _ (by positivity)]

theorem product_bound (ha : a.val ≤ 1) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hf : ContDiff ℝ ∞ f)
    (hw : ∀ i ≤ d, ‖iteratedFDeriv ℝ i (weight a z) p‖ ≤ B / a.val^i)
    (he : ∀ i ≤ d, ‖iteratedFDeriv ℝ i f p‖ ≤ D * a.val^(d-i)) (hk : k ≤ d) :
    ‖iteratedFDeriv ℝ k (fun x => weight a z x * f x) p‖ ≤ (2:ℝ)^d * (B*D) := by
  have ht : (∑ i ∈ range (k+1), (k.choose i:ℝ)) = 2^k := by
    exact_mod_cast Nat.sum_range_choose k
  refine (norm_iteratedFDeriv_mul_le (smooth_weight a z) hf p (n := k) (by simp)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk) (mul_nonneg hB hD))
  rw [← ht,sum_mul]
  refine sum_le_sum fun i hi => ?_
  have hi' := mem_range_succ_iff.mp hi
  have hp : 0 < a.val := a.property
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (hw i (hi'.trans hk)) (Nat.cast_nonneg _))
    (he _ ((Nat.sub_le k i).trans hk)) (norm_nonneg _) (by positivity)).trans
      (cancellation ha hB hD hk hi')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation
end
