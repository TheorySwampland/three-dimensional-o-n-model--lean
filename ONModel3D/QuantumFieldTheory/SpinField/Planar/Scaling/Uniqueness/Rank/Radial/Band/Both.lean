module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Band.Regular

/-! On a dense set of magnetic cluster laws both the strict and the
closed low-energy projections have common nearby cutoff functions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial

open Critical MeasureTheory Thermal
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Δ : ↥(clusterLaws ν S p) → ℝ} {σ : ↥(clusterLaws ν S p) → Crossing.Spectrum}

theorem regular_both (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (d : ∀ x : ↥(clusterLaws ν S p), Bond.Radial x.val (Δ x) (σ x))
    (hb : Bond.Recovers ν hS p) (ht : Current.BoundedTwist) :
    Dense {x | Nonempty (Projection.Regular (step d) (symmetric hν hS hp d) 3 x)} := by
  let := Equator.clusterLaws_metrizable hν hS hp
  let := isCompact_iff_compactSpace.mp (Equator.clusterLaws_compact hν hS hp)
  refine (Projection.family hν hS hp d hb ht).regular_both 3 ?_
    (symmetric_regular hν hS hp d hb ht)
  intro x
  obtain ⟨M,hM,_,he⟩ := Projection.gap hν hS hp d hb ht x (show 3 < (4 : ℝ) by norm_num)
  exact ⟨M,hM,he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial
