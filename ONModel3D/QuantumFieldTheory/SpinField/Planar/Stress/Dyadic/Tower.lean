module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Dual
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Kernel

/-!
# Comparison of predictions at nested radii

Resampling an interior after resampling a larger cube preserves the law
in the larger cube. Jensen's inequality then reduces the comparison to
the absolute expectation of a single bounded observable on the inner wall.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical NonGaussian Filter MeasureTheory
open StatisticalMechanics.LayerBridge.Exterior

variable {X : Observable} {r k : ℕ}

/-- Consistency of the two finite-volume averages, before integrating the exterior. -/
theorem gibbsAverage_tower {B Ω : Finset Site} (h : B ⊆ Ω) (hX : IsBoundedObservable X) :
    gibbsAverage Ω (gibbsAverage B X) = gibbsAverage Ω X := by
  funext σ
  exact ((updates_kernel betaChi h σ).integral (hX.integrable _)).symm

theorem prediction_le_update (hk : 0 < k) (hrk : r ≤ k) (hX : IsBoundedObservable X) :
    prediction X k ≤ ∫ σ, |gibbsAverage (box (r - 1)) X σ| ∂(freeCube k).toMeasure := by
  have ht : box (r - 1) ⊆ box (k - 1) := Cut.box_subset (Nat.sub_le_sub_right hrk 1)
  have hY := hX.gibbsAverage (box (r - 1))
  have he : prediction X k = prediction (gibbsAverage (box (r - 1)) X) k := by
    rw [prediction_wall hX.1, prediction_wall hY.1, gibbsAverage_tower ht hX]
  exact he.trans_le (prediction_le_integral hk hY.1 (hY.integrable _))

/-- A uniform comparison of wall marginals suffices for all bounded tests. -/
theorem PredictionComparison.of_wall {D : ℝ} (hD : 0 < D)
    (hcomp : ∀ᶠ r : ℕ in atTop, ∀ k, r ≤ k → ∀ X, IsBoundedObservable X →
      DependsOn X (cubeWall r : Set Site) →
      (∫ σ, |X σ| ∂(freeCube k).toMeasure) ≤ D * ∫ σ, |X σ| ∂(freeCube r).toMeasure) :
    PredictionComparison IsBoundedObservable := by
  refine ⟨D, hD, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hcomp] with r hr hc X hX hs k hrk
  rw [prediction_wall hX.1 r]
  exact (prediction_le_update (hr.trans_le hrk) hrk hX).trans
    (hc k hrk _ (hX.gibbsAverage _) (wall_dependsOn hr hX.1 hs))

theorem PredictionComparison.admissible (h : PredictionComparison IsBoundedObservable)
    (p : Part) : PredictionComparison (Admissible p) := by
  obtain ⟨D, hD, hc⟩ := h
  refine ⟨D, hD, ?_⟩
  filter_upwards [hc] with r hr X hX
  exact hr X (.of_admissible hX)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
