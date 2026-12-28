module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single

/-! The unnormalized two-source law of the actual critical bond experiment.
The missing-sign event is first projected onto the two walls and then
estimated by the one-wall comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Delete.Bond (Sample labels edge label_eq connected_mono signed record)
open Colour (Leg)
open Wall (Geometry active scale)
open XY.Current (internalBonds mem_internal)
open NonGaussian.Charge.Tail (radius)
open NonGaussian.NearLeg (cast_radius)

open NonGaussian (betaChi)
open Wall (vacuum nearScale)
open Delete (observe miss)
open scoped Topology

variable {B K n : ℕ} {p : Wall.Pair} {v : Belt Sample B K} {m d U : ℝ}

def plain : ProbabilityMeasure Sample :=
  Delete.Bond.law (fun _ => betaChi) (XY.freeState betaChi)

def source (p : Wall.Pair) : Measure Sample := p.original Prod.fst plain

instance (p : Wall.Pair) : IsFiniteMeasure (source p) :=
  p.original_finite measurable_fst _

theorem coherent (p : Wall.Pair) : ∀ᵐ ω ∂source p, Coherent ω :=
  (show source p ≪ plain.toMeasure from withDensity_absolutelyContinuous _ _).ae_le
    (Delete.Bond.ae_sign _ _)

theorem original_eq (hs : v.spin = Prod.fst)
    (hv : v.law n betaChi = Delete.law K (Ring.radius B K n) betaChi)
    (p : Wall.Pair) : (observe p B K n).original v n = source p := by
  rw [Wall.Frame.original, hs, hv, Delete.critical_law]
  rfl

theorem total (p : Wall.Pair) :
    (source p).real Set.univ = ∫ σ, p.source σ ∂vacuum := by
  rw [source, Wall.Pair.original, measureReal_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  have he : (∫⁻ ω, (ENNReal.ofReal ∘ p.source ∘ Prod.fst) ω ∂plain.toMeasure) =
      ∫⁻ σ, ENNReal.ofReal (p.source σ) ∂vacuum :=
    (lintegral_map p.source_measurable.ennreal_ofReal measurable_fst).symm.trans
      (by rw [plain, Delete.Bond.map_spin])
  rw [he, ← integral_eq_lintegral_of_nonneg_ae (.of_forall p.source_nonneg)
    p.source_measurable.aestronglyMeasurable]

theorem project (p : Wall.Pair) (B K : ℕ) (d : ℝ) (E : Bool → Set Sample)
    (M : Bool × Bool → Set Sample) {F : Set Sample} (hF : Delete.Bond.Local p.region F) :
    ((p.trial B K d E M).tilt Prod.fst plain).real F = weight B K d * (source p).real F :=
  p.event_real measurable_fst rfl (Delete.Bond.keeps (fun _ => betaChi))
    hF.measurable (hF.depends _)

private theorem read_first (p : Wall.Pair) (B K : ℕ) (d : ℝ) (E : Bool → Set Sample)
    (M : Bool × Bool → Set Sample) :
    (p.trial B K d E M).read Prod.fst plain false =
      nearScale B K d * ∫ σ, p.X σ ∂vacuum := by
  rw [Trial.read, plain, ← integral_map measurable_fst.aemeasurable
    (p.measurable false).aestronglyMeasurable, Delete.Bond.map_spin]
  change (∫ σ, nearScale B K d * p.front σ ∂vacuum) = _
  rw [integral_const_mul]
  refine congrArg (nearScale B K d * ·) ?_
  simpa [Wall.Pair.front] using
    (Wall.pull (A := p.A) p.X (H := fun _ => (1 : ℝ)) measurable_const
      (fun _ _ _ => rfl) (integrable_const _)).symm

theorem miss_bound (hs : v.spin = Prod.fst)
    (hv : v.law n betaChi = Delete.law K (Ring.radius B K n) betaChi)
    (hg : Geometry p B K n) (hc : SingleCut v p n m d U) (j : Bool × Bool) :
    (source p).real (miss B K n j) ≤
      (U * nearScale B K d / weight B K d) * ∫ σ, p.X σ ∂vacuum := by
  let E := (observe p B K n).event v n m
  have h := hc betaChi ⟨NonGaussian.Threshold.betaChi_pos.le, le_rfl⟩ j false
  rw [hs, hv, Delete.critical_law] at h
  change ((p.trial B K d E (miss B K n)).tilt Prod.fst plain).real (miss B K n j) ≤
    U * (p.trial B K d E (miss B K n)).read Prod.fst plain false at h
  have hl : Delete.Bond.Local p.region (miss B K n j) :=
    (Delete.crossing_local B K n (finTwoEquiv.symm j.1, j.2)).compl.mono
      (Delete.annulus_region hg)
  rw [project _ _ _ _ _ _ hl, read_first] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (weight_pos hg.collar hg.size),
    mul_comm _ (weight B K d), mul_assoc U]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection
end
