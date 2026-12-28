module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Likelihood

/-! Pointwise factorization of the finite-window log likelihood
as the difference between two conditional log densities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs

open Split (Mask Core Base Outer separate paste radial density rim trial readings)

variable (S : Mask h)

variable {n : ℕ} (hn : h ≤ n)

def erased : Test (Patch n) := mean (coreIn S hn) (marginal n)

theorem erased_pos (x : Config (Patch n)) : 0 < erased S hn x :=
  mean_positive _ (marginal_pos _) _

theorem erased_self (σ : Angle) :
    erased S (le_refl h) (coord h σ) = outer S (view S σ).1 := by
  refine integral_congr_ae (.of_forall fun x => ?_)
  change marginal h (substitute (coreIn S (le_refl h)) (coord h σ,x)) =
    marginal h ((separate S).symm ((view S σ).1,x))
  rw [← embedding]
  have he : separate S (coord h (replace S σ x)) = ((view S σ).1,x) :=
    view_replace S σ x
  rw [← he,Homeomorph.symm_apply_apply]

theorem local_density (σ : Angle) :
    coreWeight S hn (coord n σ) = marginal h (coord h σ) /
      erased S (le_refl h) (coord h σ) := by
  rw [coreWeight_coord,root_sq,erased_self]
  change marginal h ((separate S).symm (separate S (coord h σ))) / _ = _
  rw [Homeomorph.symm_apply_apply]

def score (σ : Angle) :=
  Real.log (marginal n (coord n σ)) - Real.log (erased S hn (coord n σ))

theorem log_ratio (σ : Angle) :
    Real.log (ratio S hn (coord n σ)) = score S hn σ - score S (le_refl h) σ := by
  have hr : ratio S hn (coord n σ) =
      marginal n (coord n σ) / (erased S hn (coord n σ) * coreWeight S hn (coord n σ)) := rfl
  rw [hr,Real.log_div (marginal_pos _ _).ne'
    (mul_pos (erased_pos _ _ _) (coreWeight_pos _ _ _)).ne',
    Real.log_mul (erased_pos _ _ _).ne' (coreWeight_pos _ _ _).ne',local_density,
    Real.log_div (marginal_pos _ _).ne' (erased_pos _ _ _).ne',score,score]
  ring

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
