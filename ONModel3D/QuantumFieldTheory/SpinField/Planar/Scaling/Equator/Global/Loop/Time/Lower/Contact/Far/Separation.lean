module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Surface.Exterior
import Mathlib.Topology.MetricSpace.Thickening

/-! Rectangular generators of the inner algebra commute with the net on its exterior. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Surface

open Filter Set MeasureTheory StatisticalMechanics Metric
open UniqueCFT.Entropy.Planar UniqueCFT.Entropy.PulseWord.Algebra
open Light (Index)
open Light.Plane
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {t : ℕ → ℝ}
  {U : Ultrafilter ℕ} {V : Ultrafilter Index}
  {hν : IsFreeBoundaryState betaChi ν} {hV : (V : Filter Index) ≤ Light.mesh U}
  {ht : Tendsto t U atTop}

theorem ExteriorTest.apart (hTest : ExteriorTest hν hV ht) {D E : Set ℂ}
    (hD : IsOpen D) (hED : Disjoint E D) :
    Apart (localNet hν hV ht E) (localNet hν hV ht D) := by
  apply algebra_apart (fun _ h => operatorsOn_star _ _ _ h)
  rintro _ ⟨P,Y,hP,hY,rfl⟩ _ ⟨Q,X,hQ,hX,rfl⟩
  obtain ⟨a,b,hab,hQ⟩ := hQ
  obtain ⟨K,_,hKE,hP⟩ := InRect.at_set hP
  obtain ⟨δ,hδ,hthick⟩ := (compact_rectangle a b).exists_cthickening_subset_open hD hab
  have hsep : ∀ᶠ p : Index in V, ∀ y ∈ P p.1 p.2.1, ∀ z ∈ rectangle a b,
      δ ≤ dist (samplePoint t p.1 y) z := by
    filter_upwards [hP] with p hp y hy z hz
    apply le_of_not_gt
    intro hd
    exact Set.disjoint_left.mp hED (hKE (hp y hy))
      (hthick (mem_cthickening_of_dist_le _ z δ _ hz hd.le))
  exact (hTest.commute hδ hQ hsep hX hY).symm.eq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Surface
end
