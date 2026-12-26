module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Extraction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Simon

/-! First-failure recursion with an independently specified part of the
stopping cost charged to the prefix. The remaining cost will be handled
by a double mark on the original graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Simon

open NonGaussian Bridge Bridge.Sector
open Scaling.Endpoint.Simon (hold_scale continuation_le)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Bridge.Graph I E)
  (t : I → ℝ) (b : I) (s : I → ℝ)

def price (a : I) : ℝ := ∑ j, g.jump a j * (s j * response g 1 j b)

def excess (a : I) (q : I → ℝ) : ℝ :=
  (1 - s a) * source g q a b * vacuum g t -
    endpoint g (t * q) (price g b s) a * vacuum g 1

theorem continuous_excess (a : I) : Continuous (excess g t b s a) :=
  ((continuous_const.mul (continuous_source g a b)).mul continuous_const).sub
    (((continuous_endpoint g _ a).comp (continuous_const.mul continuous_id)).mul continuous_const)

theorem endpoint_price (a : I) : endpoint g t (price g b s) a = vacuum g t *
    ∑ u, ∑ v, g.jump u v * response g t a u * s v * response g 1 v b := by
  rw [endpoint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [source_eq, price, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

private theorem scaled_endpoint (h0 : 0 ≤ t) {q : I → ℝ} (hq : 0 ≤ q) (a : I) (w : I → ℝ) :
    endpoint g (t * q) w a = t a *
      ((∫ y in (0 : ℝ)..q a, vacuum g (t * Function.update q a y)) * w a +
        ∑ j, g.jump a j * ∫ y in (0 : ℝ)..q a, endpoint g (t * Function.update q a y) w j) := by
  rw [endpoint_step g (t * q) (fun i => mul_nonneg (h0 i) (hq i)),
    intervalIntegral.integral_mul_const, hold_scale t q a (vacuum g),
    mul_add (t a), mul_assoc, Finset.mul_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => by
    rw [hold_scale t q a (fun r => endpoint g r w j), mul_left_comm])

/-- The cost at each destination is controlled by the full response.
Only the factor t at the current site is needed to propagate the remainder. -/
theorem prefix_step (h0 : 0 ≤ t) (h1 : t ≤ 1) (hb : t b = 0) (hs : 0 ≤ s)
    {q : I → ℝ} (hq : 0 ≤ q) (hQ : q ≤ 1) (a : I) :
    t a * source g q a b * vacuum g t - endpoint g (t * q) (price g b s) a * vacuum g 1 ≤
      t a * ∑ j, g.jump a j * ∫ y in (0 : ℝ)..q a, excess g t b s j (Function.update q a y) := by
  by_cases he : a = b
  · rw [he, scaled_endpoint g t h0 hq, hb]
    simp
  rw [source_step g q hq, ite_eq_right he, zero_add, scaled_endpoint g t h0 hq,
    mul_assoc (t a), mul_assoc (t a), ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (h0 a)
  rw [price, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have hu := continuous_section q a
  have hi := (continuous_source g j b).comp hu
  have hj := (continuous_endpoint g (price g b s) j).comp ((continuous_const (y := t)).mul hu)
  rw [mul_left_comm _ (g.jump a j), ← mul_add, mul_assoc (g.jump a j),
    mul_assoc (g.jump a j), ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (g.jump_nonneg a j)
  unfold excess
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
  · linarith only [mul_le_mul_of_nonneg_right (continuation_le g t b h0 h1 hq hQ a j) (hs j)]
  · exact ((continuous_const.mul hi).mul continuous_const).intervalIntegrable _ _
  · exact (hj.mul continuous_const).intervalIntegrable _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Simon
end
