module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Weight

/-! The Haar density computed for a finite window integrates
every continuous observable under the actual redrawn law. -/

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

open scoped ENNReal

variable {n : ℕ} (hn : h ≤ n)

theorem redraw_integral (f : Test (Patch n)) :
    (∫ σ, f (coord n σ) ∂redrawn S) =
      ∫ σ, mean (coreIn S hn) (coreWeight S hn * f) (coord n σ) ∂vacuum := by
  let F := f.comp (coord n)
  have hp (p : Pair S) : 0 ≤ likelihood S p := sq_nonneg _
  have hi : Integrable (fun p => likelihood S p * F (overwrite S p))
      (vacuum.prod (prior (Core S))) :=
    ((likelihood S).continuous.mul (F.continuous.comp (overwrite S).continuous)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  change (∫ σ, F σ ∂redrawn S) = _
  rw [redrawn,integral_map (overwrite S).continuous.measurable.aemeasurable
    F.continuous.aestronglyMeasurable,integral_withDensity_eq_integral_toReal_smul
    (likelihood S).continuous.measurable.ennreal_ofReal (.of_forall fun _ =>
      ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp _),smul_eq_mul]
  refine (integral_prod _ hi).trans (integral_congr_ae (.of_forall fun σ => ?_))
  refine integral_congr_ae (.of_forall fun x => ?_)
  change likelihood S (σ,x) * f (coord n (replace S σ x)) =
    (coreWeight S hn * f) (substitute (coreIn S hn) (coord n σ,x))
  rw [ContinuousMap.mul_apply,coreWeight_at,embedding S hn]

theorem redrawn_law (f : Test (Patch n)) :
    (∫ σ, f (coord n σ) ∂redrawn S) =
      ∫ q, f q * reweighted S hn q ∂prior (Patch n) := by
  rw [redraw_integral S hn,law,← mean_balance]
  refine integral_congr_ae (.of_forall fun q => ?_)
  simp only [reweighted,ContinuousMap.mul_apply]
  ring

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
