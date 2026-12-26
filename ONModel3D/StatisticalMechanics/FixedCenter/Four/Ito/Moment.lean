module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito.Decomposition
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh.Gaussian
import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Gaussian
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic

/-! Gaussian moment scaling in the maximum norm and the exact centering of
the quadratic variation of a single mesh step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito

open Mesh MeasureTheory ProbabilityTheory

variable {ι : Type} [Fintype ι] {Δ : ℝ}

def moment (ι : Type) [Fintype ι] (r : ℕ) :=
  ∫ z : State ι, ‖z‖ ^ (2*r) ∂step ι 1

theorem moment_nonneg (ι : Type) [Fintype ι] (r : ℕ) : 0 ≤ moment ι r :=
  integral_nonneg fun z => pow_nonneg (norm_nonneg z) _

theorem integrable_power (ι : Type) [Fintype ι] (Δ : ℝ) (r : ℕ) :
    Integrable (fun y : State ι => ‖y‖ ^ r) (step ι Δ) := by
  have := gaussian_step ι Δ
  exact (IsGaussian.memLp_id (step ι Δ) r (by simp)).integrable_norm_pow'

theorem scale_preserving (ι : Type) [Fintype ι] (hΔ : 0 ≤ Δ) :
    MeasurePreserving (fun z => Real.sqrt Δ • z) (step ι 1) (step ι Δ) := by
  refine ⟨by fun_prop, ?_⟩
  simpa [step, Five.Heat.noise, Real.sq_sqrt hΔ] using
    Five.Heat.map_noise (Real.sqrt Δ) (0 : State ι)

theorem integral_power (ι : Type) [Fintype ι] (hΔ : 0 ≤ Δ) (r : ℕ) :
    (∫ y : State ι, ‖y‖ ^ (2*r) ∂step ι Δ) = Δ ^ r * moment ι r := by
  have he := (scale_preserving ι hΔ).hasLaw.integral_comp
    (integrable_power ι Δ (2*r)).aestronglyMeasurable
  rw [← he]
  simp only [Function.comp_apply, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg Δ),
    mul_pow, pow_mul, Real.sq_sqrt hΔ, integral_const_mul, moment]

theorem integral_coordinate (Δ : ℝ) (i : ι) :
    (∫ y : State ι, y i ∂step ι Δ) = 0 :=
  ((coordinate_preserving Δ i).hasLaw.integral_comp
    measurable_id.aestronglyMeasurable).trans integral_id_gaussianReal

variable [DecidableEq ι]

theorem integrable_innovation (Δ : ℝ) (i j : ι) :
    Integrable (innovation Δ i j) (step ι Δ) := by
  have h (k : ι) := (coordinate_preserving Δ k).hasLaw.hasGaussianLaw.memLp_two
  exact ((h i).integrable_mul (h j)).sub (integrable_const _)

theorem integral_innovation (hΔ : 0 < Δ) (i j : ι) :
    (∫ y, innovation Δ i j y ∂step ι Δ) = 0 := by
  have h (k : ι) := (coordinate_preserving Δ k).hasLaw.hasGaussianLaw.memLp_two
  have hcov := cov_axis hΔ i j
  simp only [covariance, integral_coordinate, sub_zero] at hcov
  have hi : Integrable (fun y : State ι => y i * y j) (step ι Δ) := (h i).integrable_mul (h j)
  unfold innovation
  rw [integral_sub hi (integrable_const _), hcov, integral_const]
  simp

theorem innovation_bound (hΔ : 0 ≤ Δ) (i j : ι) (y : State ι) :
    |innovation Δ i j y| ≤ Δ + ‖y‖ ^ 2 := by
  refine (abs_sub _ _).trans ?_
  rw [add_comm, abs_mul, sq]
  refine add_le_add ?_ (mul_le_mul (coordinate_le y i) (coordinate_le y j)
    (abs_nonneg _) (norm_nonneg _))
  split <;> simp [abs_of_nonneg hΔ, hΔ]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito
end
