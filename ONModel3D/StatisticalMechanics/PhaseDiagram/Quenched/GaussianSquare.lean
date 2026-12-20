module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Gaussian square exponentials in continuity/quenched.md, lines 65–75,
and longitudinal-zero/sparse.md, line 55. We first integrate the density
for every parameter below the pole. The smaller interval gives an
exponential bound linear in the sum of the diagonal coefficients. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open MeasureTheory ProbabilityTheory

variable {t : ℝ}

theorem integral_gaussian_square (h : 2 * t < 1) :
    (∫ x, Real.exp (t * x ^ 2) ∂gaussianReal 0 1) = Real.sqrt ((1 - 2 * t)⁻¹) := by
  have he (x : ℝ) : gaussianPDFReal 0 1 x • Real.exp (t * x ^ 2) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - t) * x ^ 2) := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul,
      mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [he]
  rw [integral_const_mul, integral_gaussian, ← Real.sqrt_inv,
    ← Real.sqrt_mul (by positivity)]
  have ht : 0 < 1 / 2 - t := by linarith
  have hs : 0 < 1 - 2 * t := by linarith
  congr 1
  field_simp

theorem integrable_gaussian_square (h : 2 * t < 1) :
    Integrable (fun x : ℝ => Real.exp (t * x ^ 2)) (gaussianReal 0 1) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_gaussian_square h]
  exact (Real.sqrt_pos.mpr (inv_pos.mpr (sub_pos.mpr h))).ne'

private theorem sqrt_inv_le_exp (ht : 0 ≤ t) (h : 2 * t ≤ 1 / 2) :
    Real.sqrt ((1 - 2 * t)⁻¹) ≤ Real.exp (2 * t) := by
  have hp : 0 < 1 - 2 * t := by linarith
  refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le, ?_⟩
  rw [inv_le_iff_one_le_mul₀ hp, sq, ← Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hp.le)
  nlinarith only [mul_nonneg ht (sub_nonneg.mpr h)]

theorem gaussian_square (ht : 0 ≤ t) (h : 2 * t ≤ 1 / 2) :
    Integrable (fun x : ℝ => Real.exp (t * x ^ 2)) (gaussianReal 0 1) ∧
      (∫ x, Real.exp (t * x ^ 2) ∂gaussianReal 0 1) ≤ Real.exp (2 * t) := by
  have h' : 2 * t < 1 := by linarith
  exact ⟨integrable_gaussian_square h',
    (integral_gaussian_square h').trans_le (sqrt_inv_le_exp ht h)⟩

variable {T : Type*} [Fintype T]

private theorem exp_square_prod (t : ℝ) (b z : T → ℝ) :
    Real.exp (t * ∑ i, b i * (z i) ^ 2) = ∏ i, Real.exp (t * b i * (z i) ^ 2) := by
  rw [Finset.mul_sum, Real.exp_sum]
  simp only [mul_assoc]

theorem integral_gaussian_square_pi (b : T → ℝ) (h : ∀ i, 2 * t * b i < 1) :
    (∫ z : T → ℝ, Real.exp (t * ∑ i, b i * (z i) ^ 2)
      ∂Measure.pi (fun _ : T => gaussianReal 0 1)) =
      ∏ i, Real.sqrt ((1 - 2 * t * b i)⁻¹) := by
  simp_rw [exp_square_prod]
  rw [integral_fintype_prod_eq_prod (fun i x => Real.exp (t * b i * x ^ 2))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mul_assoc 2 t]
  exact integral_gaussian_square (by rw [← mul_assoc]; exact h i)

theorem integrable_gaussian_square_pi (b : T → ℝ) (h : ∀ i, 2 * t * b i < 1) :
    Integrable (fun z : T → ℝ => Real.exp (t * ∑ i, b i * (z i) ^ 2))
      (Measure.pi (fun _ : T => gaussianReal 0 1)) := by
  simp_rw [exp_square_prod]
  refine Integrable.fintype_prod (f := fun i x => Real.exp (t * b i * x ^ 2)) ?_
  intro i
  exact integrable_gaussian_square (by rw [← mul_assoc]; exact h i)

theorem gaussian_square_pi (b : T → ℝ) (ht : 0 ≤ t) (hb : ∀ i, 0 ≤ b i)
    (h : ∀ i, 2 * t * b i ≤ 1 / 2) :
    Integrable (fun z : T → ℝ => Real.exp (t * ∑ i, b i * (z i) ^ 2))
      (Measure.pi (fun _ : T => gaussianReal 0 1)) ∧
      (∫ z : T → ℝ, Real.exp (t * ∑ i, b i * (z i) ^ 2)
        ∂Measure.pi (fun _ : T => gaussianReal 0 1)) ≤ Real.exp (2 * t * ∑ i, b i) := by
  have h' (i : T) : 2 * t * b i < 1 := (h i).trans_lt (by norm_num)
  refine ⟨integrable_gaussian_square_pi b h', ?_⟩
  rw [integral_gaussian_square_pi b h', Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) fun i _ => ?_
  rw [mul_assoc 2 t]
  exact sqrt_inv_le_exp (mul_nonneg ht (hb i)) (by rw [← mul_assoc]; exact h i)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
