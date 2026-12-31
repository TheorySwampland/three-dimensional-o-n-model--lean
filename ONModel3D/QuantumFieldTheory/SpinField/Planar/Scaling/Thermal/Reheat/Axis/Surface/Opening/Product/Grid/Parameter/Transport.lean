module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Rows.Extraction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Exterior.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Grid.Parameter.Transport
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Aligned.Limits

/-! Each regular window transports the original aligned spin record to
its footprint. The exterior predictions are strongly continuous at the
same regular parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Grid.Parameter

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open Equator.Contact Equator.Contact.Outer Equator.Contact.Outer.Multiply
open Equator.Contact.Outer.Multiply.Grid Equator.Contact.Outer.Multiply.Grid.Parameter
open Equator.Loop.Time.Light
open UniqueCFT.Entropy
open Set
open Entry.Reveal (seen)
open Recovery.Plane.Contact (sampledInformation exceptional)
open Recovery.Plane.Footprint (J)
open Recovery.Strong.Mesh (field)
open UniqueCFT.Entropy.Kosaki (lpMeas_mono)
open scoped Topology

variable {K E : Set ℂ} (g : Collar K E)
variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {β : ℕ → Band} {S : LatticeFamily} {z : ℕ → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2} {t : ℕ → ℝ}
    (r : Realization ρ β μ π G (fun n => field S (fun _ => z n) (a n)))
    (hS : IsRawField S) (hβ : Reheat.Realization S β a z μ)
include r hS hβ in
/-- Strong transport at the exact aligned sites of each region. -/
theorem record_transport (_ht : Tendsto t atTop atTop)
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹) (hi : Expands r)
    {w : ℝ} (hw : w ∈ Ioo (0:ℝ) 1) (hreg : ∀ i : Domain, w ∉ exceptional μ (g.region i))
    (i : Domain) :
    Transports ρ β μ π G (fun n => seen ↑(sites t alignedPose (g.region i w) n))
      (J μ (g.region i w)) := by
  rw [← show (fun n => sampledInformation (a n) (g.region i w)) =
    (fun n => seen ↑(sites t alignedPose (g.region i w) n)) from
      funext (sampledInformation_aligned he (g.region_window i w))]
  refine Opening.transport r hS hβ
    (fun n => Recovery.Cell.information_le _) (hreg i) (fun s _ => g.region_open i s) ?_ ?_
  · intro s hs c δ hδ hc x hx hb
    obtain ⟨f,hf,hlim⟩ := Opening.interior r hi (g.region_open i s) c δ hδ hc x hx hb
    refine ⟨f,fun n => lpMeas_mono ρ (MeasurableSpace.comap_mono ?_) (hf n),hlim⟩
    exact sampledInformation_mono (a n) (g.region_mono i hs.le)
  intro s hs
  obtain ⟨e,he',hclose⟩ := g.region_buffer i hw hs
  have hc := Guard.corner Planar.Current.bounded_twist
  exact Opening.Exterior.limit r hS hβ (Opening.plane r hS hβ hc) hc
    (Guard.slit_of_twist Planar.Current.bounded_twist) he' (g.region_open i s) hclose

include r hS hβ in
theorem tracks (ht : Tendsto t atTop atTop)
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹) (hi : Expands r)
    {w : ℝ} (hw : w ∈ Ioo (0:ℝ) 1) (hreg : ∀ i : Domain, w ∉ exceptional μ (g.region i))
    (i : Domain) : Product.Rows.Tracks ρ β μ π G (sites t alignedPose (g.region i w)) :=
  ⟨_,record_transport g r hS hβ ht he hi hw hreg i⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Grid.Parameter
end
