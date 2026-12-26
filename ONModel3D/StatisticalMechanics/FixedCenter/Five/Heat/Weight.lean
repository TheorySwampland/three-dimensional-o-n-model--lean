module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Noise
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Multiplying a velocity by a bounded Lipschitz function of each observed
coordinate. Use the weight at the noisy reading to form a trial predictor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat

open MeasureTheory ProbabilityTheory Set

variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W v : Ω → ι → ℝ} {σ L : ℝ}
local notation "E" => (ι → ℝ)

/-- Multiply each velocity component by the weight at the corresponding position. -/
def weighted (m : ι → ℝ → ℝ) (x v : E) : E := fun i => m i (x i) * v i

/-- Uniform assumptions on the coordinate weights. -/
structure WeightBound (m : ι → ℝ → ℝ) (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  bound : ∀ i x, |m i x| ≤ 1
  lip : ∀ i x y, |m i x - m i y| ≤ B * |x - y|

variable {m : ι → ℝ → ℝ} {B : ℝ}

namespace WeightBound

omit [Fintype ι] in
theorem continuous (h : WeightBound m B) (i : ι) : Continuous (m i) := by
  refine (LipschitzWith.of_dist_le_mul (K := B.toNNReal) ?_).continuous
  intro x y
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ h.nonneg]
  exact h.lip i x y

omit [Fintype ι] in
theorem weighted_bound (h : WeightBound m B) (x : E) {y : E}
    (hy : ∀ i, |y i| ≤ L) (i : ι) : |weighted m x y i| ≤ L := by
  rw [weighted, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (h.bound i _)).trans (hy i)

omit [Fintype ι] in
theorem measurable (h : WeightBound m B) (hW : Measurable W) (hv : Measurable v) :
    Measurable (fun ω => weighted m (W ω) (v ω)) :=
  Measurable.of_eval fun i =>
    ((h.continuous i).measurable.comp ((measurable_pi_apply i).comp hW)).mul
      ((measurable_pi_apply i).comp hv)

omit [Fintype ι] in
theorem coordinate (h : WeightBound m B) (i : ι) (w x y g σ : ℝ) :
    (m i w * x - m i (w + σ * g) * y)^2 ≤
      2 * (x - y)^2 + 2 * B^2 * σ^2 * (x^2 * g^2) := by
  let z := w + σ * g
  have h1 : (m i z * (x - y))^2 ≤ (x - y)^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (h.bound _ _))
  have h2 : ((m i w - m i z) * x)^2 ≤ B^2 * σ^2 * (x^2 * g^2) := by
    have hs := pow_le_pow_left₀ (abs_nonneg _) (h.lip i w z) 2
    have he : w - z = -(σ * g) := by unfold z; ring
    rw [sq_abs, mul_pow, he, sq_abs, neg_sq, mul_pow] at hs
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right hs (sq_nonneg _)).trans_eq (by ring)
  rw [show m i w * x - m i (w + σ * g) * y =
    m i z * (x - y) + (m i w - m i z) * x by unfold z; ring]
  exact add_sq_le.trans ((mul_le_mul_of_nonneg_left (add_le_add h1 h2) zero_le_two).trans_eq
    (by ring))

end WeightBound

theorem weighted_squareError_le (h : WeightBound m B) (x y z g : E) (σ : ℝ) :
    squareError (weighted m x y) (weighted m (x + σ • g) z) ≤
      2 * squareError y z + 2 * B^2 * σ^2 * (∑ i, (y i)^2 * (g i)^2) := by
  rw [squareError, squareError, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => h.coordinate i (x i) (y i) (z i) (g i) σ

/-- The weight difference is paired with the original observable, which is independent
of the fresh Gaussian. This gives the exact `σ^2` factor with only a second moment. -/
theorem predictionLoss_weighted (μ : Measure Ω) [IsProbabilityMeasure μ] (hm : WeightBound m B)
    (hW : Measurable W) (hv : Measurable v) (hb : ∀ ω i, |v ω i| ≤ L) (hσ : 0 < σ) :
    predictionLoss μ W (fun ω => weighted m (W ω) (v ω)) σ ≤
      2 * predictionLoss μ W v σ + 2 * B^2 * σ^2 * (∫ ω, ∑ i, (v ω i)^2 ∂μ) := by
  have hf := (continuous_forecast μ hW hv hb hσ).measurable
  have hf' := forecast_bound μ hW hb hσ
  have hw := hm.measurable hW hv
  have hg := hm.measurable measurable_id hf
  have hw' (ω) := hm.weighted_bound (W ω) (hb ω)
  have hg' (z) := hm.weighted_bound z (hf' z)
  refine (predictionLoss_le μ hW hw hg hw' hg' hσ).trans ?_
  have hi := integrable_squareError μ hW hv hf hb hf' σ
  have hj := integrable_noise_weight μ hv hb
  rw [← integral_noise_weight μ hv hb, predictionLoss, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hi.const_mul _) (hj.const_mul _)]
  refine integral_mono (integrable_squareError μ hW hw hg hw' hg' σ)
    ((hi.const_mul _).add (hj.const_mul _)) fun u => ?_
  exact weighted_squareError_le hm (W u.1) (v u.1)
    (forecast μ W v σ (read W σ u)) u.2 σ

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat
end
