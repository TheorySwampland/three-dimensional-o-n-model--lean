module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Gaussian.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Bayes

/-! An isometric extension of a white report preserves the original posterior after recombination. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.White

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ProbabilityTheory ENNReal

open Matrix Displacement.Report.Gaussian
open StatisticalMechanics.FixedCenter.Five
open Posterior.Precision

variable {Ω I J K : Type} [MeasurableSpace Ω] [Fintype I] [Fintype J] [Fintype K]

def project (A : Matrix I J ℝ) (S : I → Ω → ℝ) (j : J) (ω : Ω) :=
  (Aᵀ *ᵥ signal S ω) j

def recover (A : Matrix I J ℝ) (p : Sample Ω J) : Sample Ω I :=
  (p.1,A *ᵥ p.2)

omit [MeasurableSpace Ω] [Fintype J] in
theorem projected (A : Matrix I J ℝ) (S : I → Ω → ℝ) (ω : Ω) :
    signal (project A S) ω = Aᵀ *ᵥ signal S ω := rfl

private theorem norm_sq (x y : I → ℝ) :
    (∑ j, (y j - x j)^2) = y ⬝ᵥ y - 2 * (x ⬝ᵥ y) + x ⬝ᵥ x := by
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable [DecidableEq I] {A : Matrix I J ℝ}

theorem project_dot (h : A * Aᵀ = 1) (x y : I → ℝ) :
    (Aᵀ *ᵥ x) ⬝ᵥ (Aᵀ *ᵥ y) = x ⬝ᵥ y := by
  rw [← dot_pull A, mulVec_mulVec, h, one_mulVec]

omit [MeasurableSpace Ω] in
theorem likelihood_project (h : A * Aᵀ = 1) (S : I → Ω → ℝ) (y : J → ℝ) (ω : Ω) :
    Posterior.likelihood (project A S) y ω =
      Real.exp (((A *ᵥ y) ⬝ᵥ (A *ᵥ y) - y ⬝ᵥ y) / 2) *
        Posterior.likelihood S (A *ᵥ y) ω := by
  unfold Posterior.likelihood
  rw [← Real.exp_add]
  apply congrArg Real.exp
  change -(∑ j, (y j - (Aᵀ *ᵥ signal S ω) j)^2) / 2 =
    _ + -(∑ i, ((A *ᵥ y) i - signal S ω i)^2) / 2
  rw [norm_sq, norm_sq, project_dot h, dot_pull A (signal S ω) y]
  ring

theorem post_project (h : A * Aᵀ = 1) (μ : ProbabilityMeasure Ω)
    (S : I → Ω → ℝ) (y : J → ℝ) :
    post μ (project A S) y = post μ S (A *ᵥ y) := by
  unfold post Heat.post
  apply congrArg (μ.toMeasure.withDensity)
  funext ω
  simp only [pdf_eq, density_eq, likelihood_project h, integral_const_mul,
    mul_div_mul_left _ _ (normalizer_pos _).ne',
    mul_div_mul_left _ _ (Real.exp_pos _).ne']

omit [MeasurableSpace Ω] in
theorem recover_report (h : A * Aᵀ = 1) (S : I → Ω → ℝ) (p : Sample Ω J) :
    A *ᵥ report (project A S) p = report S (recover A p) := by
  simp only [report, Heat.read, one_smul, projected, mulVec_add, mulVec_mulVec, h,
    one_mulVec, recover]

theorem mean_project (h : A * Aᵀ = 1) (μ : ProbabilityMeasure Ω)
    (S : I → Ω → ℝ) (X : Ω → ℝ) (p : Sample Ω J) :
    mean μ (project A S) X p = mean μ S X (recover A p) := by
  change (∫ ω, X ω ∂post μ (project A S) (report (project A S) p)) = _
  rw [post_project h, recover_report h]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.White
end
