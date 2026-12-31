module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Grid.Parameter.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Grid.Parameter.Digits

/-! Common digit depths for the inner extraction and the forecasts at a regular collar. -/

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
open Equator.Plane (block)
open Equator.Plane.Bridge.Bits (table)
open Recovery.Plane.Contact (exceptional)
open Recovery.Plane.Footprint (J)
open Recovery.Strong.Mesh (field)
open scoped Topology

variable {K E : Set ℂ} (g : Collar K E)
variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {β : ℕ → Band} {S : LatticeFamily} {z : ℕ → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2} {t : ℕ → ℝ}
    (r : Realization ρ β μ π G (fun n => field S (fun _ => z n) (a n)))
    (hS : IsRawField S) (hβ : Reheat.Realization S β a z μ)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    (hi : Expands r) {w : ℝ} (hw : w ∈ Ioo (0:ℝ) 1)
    (hreg : ∀ i : Domain, w ∉ exceptional μ (g.region i))

local notation "Aₛ" => sites t alignedPose (g.A w)
local notation "Cₛ" => sites t alignedPose (g.C w)
local notation "Bₛ" => sites t alignedPose (g.B w)
local notation "Dₛ" => sites t alignedPose (g.D w)
local notation "digit[" k "," A "]" => fun n => table (block (k n) (A n))

include r hS hβ ht he hi hw hreg in
set_option maxHeartbeats 2500000 in
theorem inner_digits :
    ∀ᶠ k in Multiply.Rows.depth,
      Transports ρ β μ π G digit[k,Dₛ] (J μ (g.D w)) ∧
      Transports ρ β μ π G digit[k,Cₛ] (J μ (g.C w)) ∧
      Transports ρ β μ π G digit[k,fun n => Dₛ n \ Aₛ n] (J μ (g.D w \ g.A w)) ∧
      Product.Rows.Digits ρ β μ π G (fun n => Cₛ n \ Aₛ n) k ∧
      Product.Rows.Digits ρ β μ π G (fun n => Dₛ n \ Bₛ n) k ∧
      Product.Rows.Extraction ρ β π G Aₛ Cₛ k := by
  have hD : Sweep.Window (g.D w) := g.region_window (.inl 0) w
  have hC : Sweep.Window (g.C w) := g.region_window (.inl 1) w
  have hA : Sweep.Window (g.A w) := g.A_window w
  have hB : Sweep.Window (g.B w) :=
    ⟨(g.B_closed w).measurableSet,hD.bounded.subset (subset_closure.trans (g.nested w).2.2.2.1)⟩
  have hD' : ∀ᶠ k in Multiply.Rows.depth, Transports ρ β μ π G digit[k,Dₛ] (J μ (g.D w)) :=
    Product.Rows.transport_digits r (record_transport g r hS hβ ht he hi hw hreg (.inl 0))
  have hC' : ∀ᶠ k in Multiply.Rows.depth, Transports ρ β μ π G digit[k,Cₛ] (J μ (g.C w)) :=
    Product.Rows.transport_digits r (record_transport g r hS hβ ht he hi hw hreg (.inl 1))
  have hDA := Product.Rows.transport_digits r (record_transport g r hS hβ ht he hi hw hreg (.inl 3))
  change ∀ᶠ k in Multiply.Rows.depth, Transports ρ β μ π G
    digit[k,sites t alignedPose (g.D w \ g.A w)] (J μ (g.D w \ g.A w)) at hDA
  rw [aligned_diff hD hA t] at hDA
  have hCA := Product.Rows.transport_digits r (record_transport g r hS hβ ht he hi hw hreg (.inl 2))
  change ∀ᶠ k in Multiply.Rows.depth, Transports ρ β μ π G
    digit[k,sites t alignedPose (g.C w \ g.A w)] (J μ (g.C w \ g.A w)) at hCA
  rw [aligned_diff hC hA t] at hCA
  have hDB := exterior_digits g r hS hβ ht he hi hw hreg
  change ∀ᶠ k in Multiply.Rows.depth, Transports ρ β μ π G
    digit[k,sites t alignedPose (g.D w \ g.B w)] (J μ (g.D w \ g.B w)) at hDB
  rw [aligned_diff hD hB t] at hDB
  have hExtract : ∀ᶠ k in Multiply.Rows.depth, Product.Rows.Extraction ρ β π G Aₛ Cₛ k :=
    Product.Rows.screened r hS hβ ht he alignedPose_cell hA hC (g.C_open w) (g.nested w).2.1
      (tracks g r hS hβ ht he hi hw hreg (.inl 1))
  filter_upwards [hD',hC',hDA,hCA,hDB,hExtract] with k hDk hCk hDAk hCAk hDBk hEk
  exact ⟨hDk,hCk,hDAk,⟨_,hCAk⟩,⟨_,hDBk⟩,hEk⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Grid.Parameter
end
