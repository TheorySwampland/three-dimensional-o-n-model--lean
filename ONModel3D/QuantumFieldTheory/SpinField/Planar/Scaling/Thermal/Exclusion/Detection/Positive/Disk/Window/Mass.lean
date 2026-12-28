module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Window.Compress

/-! The measured angular density has second moment equal to
its first moment, with no limiting operation. -/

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

namespace Gibbs.Window

open Split (Mask Core Base Outer separate paste radial density rim trial readings actual)
open Cross.Plane (State value agrees)

variable {n : ℕ} (S : Mask h) (hn : h ≤ n)

theorem erased_mean (g : Test (Patch n)) :
    (∫ q, g q * erased S hn q ∂prior (Patch n)) =
      ∫ q, mean (coreIn S hn) g q * erased S hn q ∂prior (Patch n) := by
  have he : mean (coreIn S hn) (erased S hn) = erased S hn := by
    ext q
    change (∫ x, mean (coreIn S hn) (marginal n) (substitute (coreIn S hn) (q,x))
      ∂prior (Core S)) = _
    simp [mean_at,erased]
  simpa only [he] using mean_balance (coreIn S hn) g (erased S hn)

theorem equal_weight (g f : Test (Patch n))
    (he : ∀ q, mean (coreIn S hn) g q = mean (coreIn S hn) f q) :
    (∫ q, g q * erased S hn q ∂prior (Patch n)) =
      ∫ q, f q * erased S hn q ∂prior (Patch n) := by
  rw [erased_mean S hn g,erased_mean S hn f]
  exact integral_congr_ae (.of_forall fun q => congrArg (· * erased S hn q) (he q))

theorem mass :
    (∫ σ, observable (readout S hn) σ ^ 2 ∂vacuum) =
      ∫ σ, observable (readout S hn) σ ∂vacuum := by
  let y := readout S hn
  let r := result S hn
  let f := wave S hn
  change (∫ σ, y (coord n σ)^2 ∂vacuum) = ∫ σ, y (coord n σ) ∂vacuum
  simp_rw [sq]
  change (∫ σ, (y*y) (coord n σ) ∂vacuum) = _
  rw [law,law]
  refine Eq.trans ?_ ((equal_weight S hn (r*r) (f*r)
    (projection_test S hn (home S hn) f (home_unit S hn))).trans ?_)
  · refine integral_congr_ae (.of_forall fun q => ?_)
    have he : r q = y q * f q := (readout_eq S hn q).symm
    simp only [ContinuousMap.mul_apply,← wave_density S hn q,he,f]
    ring
  refine integral_congr_ae (.of_forall fun q => ?_)
  have he : r q = y q * f q := (readout_eq S hn q).symm
  simp only [ContinuousMap.mul_apply,← wave_density S hn q,he,f]
  ring

end Gibbs.Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
