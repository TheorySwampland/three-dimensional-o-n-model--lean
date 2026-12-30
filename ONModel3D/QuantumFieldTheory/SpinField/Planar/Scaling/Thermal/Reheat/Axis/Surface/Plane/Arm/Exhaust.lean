module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Exhaust.Compact

/-! The compact rectangular approximations have aligned lattice
tables whose support stays inside a single bounded open window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Exhaust

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length (Band)
open scoped Topology

open Set Metric UniqueCFT.Entropy
open Equator.Contact.Outer (sites)
open Equator.Contact.Outer.Multiply (alignedPose rectangleRecord patch_le_rectangleRecord)
open Recovery.Plane.Contact (compact_rectangle)
open Recovery.Plane.Footprint (le_completed germ_le_zeroRecord)
open Recovery.Plane.Hole (Reading)
open Recovery.Plane.Local (rectangle)
open Recovery.Separation.Transfer (Square)
open Recovery.Strong.Mesh (field)
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    {β : ℕ → Band} {μ : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z a : ℕ → Spacing}
    {t : ℕ → ℝ} [IsProbabilityMeasure ρ]

/-- A unit zero-plane observable admits arbitrarily close unit magnetic
approximants whose true-angle tables are supported in one bounded window. -/
theorem approximate (r : Surface.Realization ρ β μ π G (fun i => field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (hβ : Reheat.Realization S β a z μ)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    (hi : Opening.Expands r) (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    {h : Field 2 → ℝ} (hh : Measurable[zeroRecord] h)
    (hb : ∀ φ, |h φ| ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (D : Set ℂ) (h' : Field 2 → ℝ) (b : ℕ → Reading),
      Sweep.Window D ∧ IsOpen D ∧ Measurable[zeroRecord] h' ∧
      (∀ φ, |h' φ| ≤ 1) ∧ lpNorm (h - h') 2 μ.toMeasure < ε ∧
      (∀ i j, j ∈ (b i).s → j.1 ∈ sites t alignedPose D i) ∧
      Square ρ (fun i ξ => (b i).value (π i ξ)) (h' ∘ G) := by
  obtain ⟨u,v,h',hre,him,hg,hb',hnear⟩ :=
    compact_approximation r hS hβ hu hh hb hε
  let K := rectangle u v
  let D := thickening 1 K
  have ho : IsOpen D := isOpen_thickening
  have hD : Sweep.Window D := ⟨ho.measurableSet,(compact_rectangle u v).isBounded.thickening⟩
  have hsub : K ⊆ D := self_subset_thickening zero_lt_one _
  have h0 := germ_le_zeroRecord K
  have hg' : Measurable[rectangleRecord μ D] h' :=
    hg.mono ((le_completed (h0.trans zeroRecord_le)).trans
      (patch_le_rectangleRecord hre him hsub)) le_rfl
  obtain ⟨b,hfit,hs⟩ := rectangle_reading r hi he hD ho hg' hb'
  exact ⟨D,h',b,hD,ho,hg.mono h0 le_rfl,hb',hnear,hfit,hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Exhaust
end
