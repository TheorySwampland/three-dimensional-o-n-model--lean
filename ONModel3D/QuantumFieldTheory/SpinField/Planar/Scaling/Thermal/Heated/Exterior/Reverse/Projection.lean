module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Root
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Tower
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Update

/-! Project through the inner wall before applying Jensen's inequality.
The outer update preserves the large free cube, and the cost estimate
then reads the sixth wall moment in the original small cube. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Reverse

open Critical NonGaussian MeasureTheory
open Stress.Fixed Stress.Fixed.Construction
open Displacement.Posterior
open Displacement.Report (wall)
open StatisticalMechanics (neighborhood incident_mono)

theorem projected {b m R : ℕ} {C A : ℝ} {X : Observable} {Λ : Finset Site}
    (hc : Costs b C A) (hm : b ≤ m) (hR : 2*m ≤ R) (hX : Local m X)
    (hl : box (m-1) ⊆ Λ) (hu : Λ ⊆ box R) :
    normMoment R 6 (gibbsAverage Λ X) ≤ C * normMoment m 6 (wall m X) := by
  have hm' : 0 < m := by have := hc.lower; omega
  have hi : neighborhood Λ ⊆ box (4*R) :=
    (show neighborhood Λ ⊆ neighborhood (box R) from
      Finset.union_subset_union hu (Finset.union_subset_union
        (Finset.image_mono _ (incident_mono hu)) (Finset.image_mono _ (incident_mono hu)))).trans
      (freeCube_interior (by omega : 0 < R) le_rfl)
  have hw := hX.wall hm'
  have he : gibbsAverage Λ X = gibbsAverage Λ (wall m X) :=
    (gibbsAverage_tower hl hX.bounded).symm
  have hh := hc.moment hm hR (Displacement.origin_mem R) hw 6
  rw [QFTInfra.LatticeMaximalCorrelation.shift_zero] at hh
  rw [he]
  refine le_trans ?_ hh
  have ht (Y : Observable) : normMoment R 6 Y =
      ∫ σ, power (2*6) Y σ ∂(freeCube R).toMeasure := by
    simp only [normMoment,power_twice]
  rw [ht,ht]
  have hb := power_bounded hw.bounded (2*6)
  have hp : (∫ σ, gibbsAverage Λ (power (2*6) (wall m X)) σ ∂(freeCube R).toMeasure) =
      ∫ σ, power (2*6) (wall m X) σ ∂(freeCube R).toMeasure :=
    ((Gap.Report.free_updates hi).integral (hb.integrable (freeCube R))).symm
  rw [← hp]
  exact integral_mono ((power_bounded (hw.bounded.gibbsAverage _) _).integrable _)
    ((hb.gibbsAverage _).integrable _) (power_gibbs (by decide) hw.bounded _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Reverse
