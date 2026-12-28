module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Band.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Band.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Model

/-! Simultaneous rank stability for symmetric magnetic preparations
below, at and through energy three. The upper endpoint used for the
moving projection is chosen locally on the cluster set. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial

open Critical MeasureTheory Thermal Set Module Filter
open NonGaussian (betaChi)
open Projection (low slice layer)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Δ : ↥(clusterLaws ν S p) → ℝ} {σ : ↥(clusterLaws ν S p) → Crossing.Spectrum}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (d : ∀ x : ↥(clusterLaws ν S p), Bond.Radial x.val (Δ x) (σ x))
    (hb : Bond.Recovers ν hS p) (ht : Current.BoundedTwist)

include hν hS hp d hb ht

theorem regular_band :
    let C := symmetric hν hS hp d
    Dense {x | ∃ M : ℝ, 3 < M ∧ ∀ᶠ y in 𝓝 x,
      count d C y = count d C x ∧
      y ∈ slice (step d) C 3 M (finrank ℝ (low (step d x) (C x) 3))} := by
  let := Equator.clusterLaws_metrizable hν hS hp
  let := isCompact_iff_compactSpace.mp (Equator.clusterLaws_compact hν hS hp)
  let C := symmetric hν hS hp d
  have h := Projection.family hν hS hp d hb ht
  have hs := h.regular_slice 3 fun x => by
    obtain ⟨M,hM,_,he⟩ := Projection.gap hν hS hp d hb ht x (show 3 < (4 : ℝ) by norm_num)
    exact ⟨M,hM,he⟩
  have hc := symmetric_regular hν hS hp d hb ht
  refine (hc.inter_of_isOpen_left hs (Projection.isOpen_rank (count d C))).mono fun x hx => ?_
  obtain ⟨M,hM,hg⟩ := hx.2
  exact ⟨M,hM,Filter.Eventually.and hx.1 hg⟩

theorem regular_below :
    let C := symmetric hν hS hp d
    Dense {x | ∃ M : ℝ, 3 < M ∧ ∀ᶠ y in 𝓝 x,
      count d C y = count d C x ∧
      finrank ℝ (layer (step d y) (C y) (Iio 3)) =
        finrank ℝ (layer (step d x) (C x) (Iio 3)) ∧
      y ∈ slice (step d) C 3 M (finrank ℝ (low (step d x) (C x) 3))} := by
  let C := symmetric hν hS hp d
  have h := Projection.family hν hS hp d hb ht
  have he (x : ↥(clusterLaws ν S p)) :
      finrank ℝ (low (step d x) (C x) 3) =
        finrank ℝ (layer (step d x) (C x) (Iio 3)) + count d C x := by
    let := h.finite x 3
    exact Projection.low_rank (h.heat x) (h.invariant x)
  refine (regular_band hν hS hp d hb ht).mono fun x hx => ?_
  obtain ⟨M,hM,hg⟩ := hx
  refine ⟨M,hM,?_⟩
  filter_upwards [hg] with y hy
  refine ⟨hy.1, ?_, hy.2⟩
  have hl := (he y).symm.trans (hy.2.1.trans (he x))
  rw [hy.1] at hl
  exact Nat.add_right_cancel hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial
