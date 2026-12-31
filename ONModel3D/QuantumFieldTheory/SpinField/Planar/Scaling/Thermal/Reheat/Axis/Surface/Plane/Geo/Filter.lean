module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Geo.Model
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Open
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge.Result

/-! The thermal filter estimate closes the physical construction
on each realizing grid, with arbitrary cofinal ultrafilters. -/


@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open scoped Topology

open Light.Plane (nested nested_le)
open Critical Critical.Interaction
open Equator.Contact.Outer.Multiply (Opens)
open Recovery.Strong.Mesh (field)

variable {S : LatticeFamily} {Q : FieldLaw 2} {b : ℕ → Length.Band}
    {a z : ℕ → Spacing} {t : ℕ → ℝ} {η c L : ℝ}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    (r : Surface.Realization ρ b Q π G (fun n => field S (fun _ => z n) (a n)))
    (hS : IsRawField S) (h : Reheat.Realization S b a z Q)
    (hu : (U : Filter ℕ) ≤ atTop) (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    (hg : Growth η c L) (hη : 0 < η) (hc : 0 < c) (hL : 0 < L)

local notation "htU" => ht.mono_left hu
local notation "hv" => nested_le U hW
local notation "H" => Hilbert b hv htU
local notation "Ω" => origin b hv htU
local notation "C" => time b hv htU
local notation "T" => Cone.Physical.translation b hW htU

local notation "N" => localNet b hv htU
local notation "R" => realize b hv htU
local notation "V" => nested U W

include r hS h hu hW ht he hg hη hc hL

set_option maxHeartbeats 1200000 in
theorem geo_of_filter (hf : Strip.FilterEstimate) :
    ∃ P : Physical.Frame Ω N T C, TopologicalSpace.SeparableSpace H ∧ Nonempty (Geo b t U V P.model) := by
  have hm : Tendsto (fun i => Real.exp (t i) * Thermal.m (b i)) atTop (𝓝 0) := by
    simpa only [he, inv_inv] using h.mass
  have hs (U' : Ultrafilter ℕ) (hu' : (U' : Filter ℕ) ≤ atTop) :
      Strip.StripTest b hW (ht.mono_left hu') :=
    hf.exterior.strip b hW (ht.mono_left hu') (hm.mono_left hu')
  have hi : Opening.Expands r := Opening.expands_of_strip r hS h hW ht he hs
  have ho : Opens R N t := Opening.opens_of_expands r hS h hu hW ht he hi
  exact geo_of_open r hS h hu hW ht he hg hη hc hL hf hi ho
    (Enlarge.enlargement_of_expands r hS h hu hW ht he hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane
end
