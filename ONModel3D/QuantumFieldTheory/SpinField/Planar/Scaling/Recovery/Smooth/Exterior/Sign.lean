module

public import Mathlib.Probability.Moments.Covariance
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import MaximalCorrelation.Covariance

/-!
# A signed conditional test for the fourth-moment estimate

Against a fixed exterior test the covariance is integration against
the centered conditional expectation. Its sign is the bounded test
that realizes the first absolute moment.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior

open MeasureTheory ProbabilityTheory
open QFTInfra.LatticeMaximalCorrelation (sq_le_of_quadratic)

variable {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} {X Y Z : Ω → ℝ}

def sign (Z : Ω → ℝ) (ω : Ω) : ℝ := if 0 ≤ Z ω then 1 else -1

theorem sign_measurable (hZ : Measurable[m] Z) : Measurable[m] (sign Z) := by
  let _ : MeasurableSpace Ω := m
  exact Measurable.ite (measurableSet_le measurable_const hZ) measurable_const measurable_const

theorem sign_abs (Z : Ω → ℝ) (ω : Ω) : |sign Z ω| = 1 := by
  unfold sign
  split <;> simp

theorem sign_product (Z : Ω → ℝ) (ω : Ω) : sign Z ω * Z ω = |Z ω| := by
  unfold sign
  split
  · rw [one_mul,abs_of_nonneg (by assumption)]
  rw [neg_one_mul,abs_of_neg (lt_of_not_ge (by assumption))]

theorem signed_square (h₀ : Integrable Z μ) (h₁ : Integrable (X * Z) μ)
    (h₂ : Integrable (fun ω => X ω ^ 2 * |Z ω|) μ) :
    (∫ ω, X ω * Z ω ∂μ)^2 ≤
      (∫ ω, |Z ω| ∂μ) * (∫ ω, X ω ^ 2 * |Z ω| ∂μ) := by
  apply sq_le_of_quadratic
  intro t
  have h₁' : Integrable (fun ω => X ω * Z ω) μ := h₁
  rw [← integral_mul_const, ← integral_const_mul, ← integral_mul_const,
    ← integral_add (h₀.abs.mul_const _) ((h₁'.const_mul _).mul_const _),
    ← integral_add ((h₀.abs.mul_const _).fun_add ((h₁'.const_mul _).mul_const _)) h₂]
  refine integral_nonneg fun ω => ?_
  change (0:ℝ) ≤ _
  rcases le_total 0 (Z ω) with h | h
  · rw [abs_of_nonneg h]
    nlinarith only [mul_nonneg (sq_nonneg (X ω + t)) h]
  rw [abs_of_nonpos h]
  nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (X ω - t)) h]

def residual (μ : Measure Ω) (m : MeasurableSpace Ω) (Y : Ω → ℝ) : Ω → ℝ :=
  μ[fun ω => Y ω - ∫ ξ, Y ξ ∂μ | m]

theorem residual_measurable (μ : Measure Ω) (m : MeasurableSpace Ω) (Y : Ω → ℝ) :
    Measurable[m] (residual μ m Y) :=
  stronglyMeasurable_condExp.measurable

variable [IsProbabilityMeasure μ]

theorem residual_memLp (m : MeasurableSpace Ω) (hy : MemLp Y 2 μ) :
    MemLp (residual μ m Y) 2 μ := by
  exact (hy.sub (memLp_const (∫ ξ, Y ξ ∂μ))).condExp one_le_two

theorem residual_pair (hm : m ≤ m₀) (hX : Measurable[m] X) (hx : MemLp X 2 μ)
    (hy : MemLp Y 2 μ) :
    covariance X Y μ = ∫ ω, X ω * residual μ m Y ω ∂μ := by
  let F (ω : Ω) := Y ω - ∫ ξ, Y ξ ∂μ
  have hf : MemLp F 2 μ := hy.sub (memLp_const _)
  have hu := condExp_mul_of_stronglyMeasurable_left hX.stronglyMeasurable
    (hx.integrable_mul hf) (hf.integrable one_le_two)
  refine Eq.trans ?_ (integral_congr_ae hu)
  rw [integral_condExp hm,covariance_eq_sub hx hy]
  simp only [F,Pi.mul_apply,mul_sub]
  have hxy : Integrable (fun ω => X ω * Y ω) μ := hx.integrable_mul hy
  rw [integral_sub hxy ((hx.integrable one_le_two).mul_const _),
    integral_mul_const]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior
end
