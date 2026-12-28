module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Sign
import ONModel3D.StatisticalMechanics.FixedCenter.Four.Noise.Moment
import MaximalCorrelation.Covariance

/-!
# Fourth moments on the inner side

Weighted Cauchy–Schwarz splits a covariance into two pairings.
Test the first with the sign of the conditional prediction and
the second with that sign times the square of the reading.
The unit-test coefficient is unchanged.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior

open MeasureTheory ProbabilityTheory
open StatisticalMechanics.FixedCenter.Four.Noise (memLp_square)
open QFTInfra.LatticeMaximalCorrelation (covariance_sq_le)

variable {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} {B : ℝ}

/-- The hypothesis only needs to hold for a single choice of the
outer reading. -/
theorem fourth_of_unit (hm : m ≤ m₀) (hX : Measurable[m] X)
    (hx : MemLp X 4 μ) (hy : MemLp Y 2 μ)
    (hb : ∀ f : Ω → ℝ, Measurable[m] f → (∀ ω, |f ω| ≤ 1) → covariance f Y μ ^ 2 ≤ B) :
    covariance X Y μ ^ 4 ≤ B * ((∫ ω, X ω ^ 4 ∂μ) * ∫ ω, Y ω ^ 2 ∂μ) := by
  let Z := residual μ m Y
  let F := sign Z
  let G (ω : Ω) := X ω ^ 2 * F ω
  have hz : MemLp Z 2 μ := residual_memLp m hy
  have hF : Measurable[m] F := sign_measurable (residual_measurable μ m Y)
  have hf : MemLp F 2 μ := MemLp.of_bound (hF.mono hm le_rfl).aestronglyMeasurable 1
    (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (sign_abs Z ω).le)
  have hG : Measurable[m] G := (hX.pow_const 2).mul hF
  have hsq := memLp_square hx
  have hg : MemLp G 2 μ := by
    refine hsq.mono' (hG.mono hm le_rfl).aestronglyMeasurable (.of_forall fun ω => ?_)
    simp only [G,F,Real.norm_eq_abs,abs_mul,sign_abs,mul_one]
    exact (abs_of_nonneg (sq_nonneg (X ω))).le
  have he : (∫ ω, |Z ω| ∂μ) = covariance F Y μ := by
    rw [residual_pair hm hF hf hy]
    exact integral_congr_ae (.of_forall fun ω => (sign_product Z ω).symm)
  have he' : (∫ ω, X ω ^ 2 * |Z ω| ∂μ) = covariance G Y μ := by
    rw [residual_pair hm hG hg hy]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    change X ω ^ 2 * |Z ω| = X ω ^ 2 * sign Z ω * Z ω
    rw [mul_assoc,sign_product]
  have hx' : MemLp X 2 μ := hx.mono_exponent (by norm_num)
  have hl := signed_square (hz.integrable one_le_two) (hx'.integrable_mul hz)
    (hsq.integrable_mul hz.norm)
  rw [he,he',← residual_pair hm hX hx' hy] at hl
  have hg' : variance G μ ≤ ∫ ω, X ω ^ 4 ∂μ := by
    refine (variance_le_expectation_sq hg.aestronglyMeasurable).trans_eq ?_
    refine integral_congr_ae (.of_forall fun ω => ?_)
    change (X ω ^ 2 * sign Z ω)^2 = X ω ^ 4
    rw [mul_pow,← sq_abs (sign Z ω),sign_abs,one_pow,mul_one,← pow_mul]
  have ht : covariance G Y μ ^ 2 ≤ (∫ ω, X ω ^ 4 ∂μ) * ∫ ω, Y ω ^ 2 ∂μ :=
    (covariance_sq_le hg hy).trans (mul_le_mul hg'
      (variance_le_expectation_sq hy.aestronglyMeasurable)
      (variance_nonneg _ _) (integral_nonneg fun _ => by positivity))
  have hf' := hb F hF fun ω => (sign_abs Z ω).le
  rw [show 4 = 2*2 by rfl,pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) hl 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul hf' ht (sq_nonneg _) ((sq_nonneg _).trans hf')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior
end
