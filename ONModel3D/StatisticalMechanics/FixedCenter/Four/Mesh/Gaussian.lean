module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh.Increment
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Tactic

/-! The time and spatial indices form a centered jointly Gaussian array with
diagonal covariance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh

open MeasureTheory ProbabilityTheory

open Finset
variable {ι : Type} {m : ℕ} {Δ b r : ℝ}
variable [Fintype ι]

open scoped NNReal ENNReal

theorem independent_axis (ι : Type) [Fintype ι] (Δ : ℝ) :
    iIndepFun (fun i (y : State ι) => y i) (step ι Δ) :=
  iIndepFun_pi (μ := fun _ : ι => gaussianReal 0 Δ.toNNReal) (X := fun _ => id)
    (fun _ => aemeasurable_id)

theorem independent_time (m : ℕ) (ι : Type) [Fintype ι] (Δ : ℝ) :
    iIndepFun (fun j (W : Sample m ι) => W j) (law m ι Δ) :=
  iIndepFun_pi (μ := fun _ : Fin m => step ι Δ) (X := fun _ => id)
    (fun _ => aemeasurable_id)

theorem gaussian_step (ι : Type) [Fintype ι] (Δ : ℝ) : IsGaussian (step ι Δ) := by
  have hh : HasGaussianLaw id (step ι Δ) := (independent_axis ι Δ).hasGaussianLaw
    (fun i => (coordinate_preserving Δ i).hasLaw.hasGaussianLaw)
  have hg := hh.isGaussian_map
  rwa [Measure.map_id] at hg

theorem gaussian_law (m : ℕ) (ι : Type) [Fintype ι] (Δ : ℝ) :
    HasGaussianLaw id (law m ι Δ) := by
  have := gaussian_step ι Δ
  exact (independent_time m ι Δ).hasGaussianLaw
    (fun j => (increment_preserving Δ j).hasLaw.hasGaussianLaw)

theorem scalar_law (Δ : ℝ) (j : Fin m) (i : ι) :
    HasLaw (fun W : Sample m ι => W j i) (gaussianReal 0 Δ.toNNReal) (law m ι Δ) :=
  ((coordinate_preserving Δ i).comp (increment_preserving Δ j)).hasLaw

theorem cov_axis [DecidableEq ι] (hΔ : 0 < Δ) (i k : ι) :
    cov[fun y : State ι => y i, fun y : State ι => y k; step ι Δ] =
      if i = k then Δ else 0 := by
  have h (l : ι) := (coordinate_preserving Δ l).hasLaw
  by_cases he : i = k
  · subst k
    rw [ite_eq_left rfl, covariance_self (h i).aemeasurable, (h i).variance_eq,
      variance_id_gaussianReal, Real.coe_toNNReal _ hΔ.le]
  rw [ite_eq_right he]
  exact ((independent_axis ι Δ).indepFun he).covariance_eq_zero
    (h i).hasGaussianLaw.memLp_two (h k).hasGaussianLaw.memLp_two

theorem cov_increment [DecidableEq ι] (hΔ : 0 < Δ) (j l : Fin m) (i k : ι) :
    cov[fun W : Sample m ι => W j i, fun W : Sample m ι => W l k; law m ι Δ] =
      if j = l then (if i = k then Δ else 0) else 0 := by
  by_cases he : j = l
  · subst l
    have hp := increment_preserving (ι := ι) Δ j
    have ha := covariance_map_fun (μ := law m ι Δ) (measurable_pi_apply i).aestronglyMeasurable
      (measurable_pi_apply k).aestronglyMeasurable hp.measurable.aemeasurable
    rw [hp.map_eq] at ha
    rw [ite_eq_left rfl, ← ha, cov_axis hΔ]
  rw [ite_eq_right he]
  exact (((independent_time m ι Δ).indepFun he).comp (measurable_pi_apply i)
    (measurable_pi_apply k)).covariance_eq_zero (scalar_law Δ j i).hasGaussianLaw.memLp_two
      (scalar_law Δ l k).hasGaussianLaw.memLp_two

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh
end
