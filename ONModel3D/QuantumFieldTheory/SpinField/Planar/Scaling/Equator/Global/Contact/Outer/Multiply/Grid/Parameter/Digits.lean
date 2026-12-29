module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Grid.Parameter.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Magnetic.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Signal

/-! Common digit depths for the inner extraction and the forecasts at a regular collar. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Grid.Parameter

open Filter MeasureTheory Set Critical StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (block)
open Equator.Plane.Bridge (Config)
open Equator.Plane.Bridge.Bits (table)
open NonGaussian (betaChi)
open Recovery.Plane (Realization Transports)
open Recovery.Plane.Contact (exceptional)
open Recovery.Plane.Contact.Interior (Expands)
open Recovery.Plane.Footprint (J)
open Recovery.Strong.Mesh (field)
open Scaling.Equator.Loop.Time.Lower.Contact (squareUnion_window)
open scoped Topology

variable {K E : Set ℂ} (g : Collar K E)

theorem Collar.A_window (w : ℝ) : Sweep.Window (g.A w) :=
  ⟨(g.A_closed w).measurableSet,(squareUnion_window g.centers (g.innerRadius w)).bounded.closure⟩

theorem Collar.inner_separated (w : ℝ) :
    Disjoint (closure (g.C w)) (closure (g.D w \ g.B w)) := by
  have hC := (g.nested w).2.2.1
  have hE : closure (g.D w \ g.B w) ⊆ (interior (g.B w))ᶜ := by
    refine closure_minimal ?_ isOpen_interior.isClosed_compl
    intro z hz
    exact fun hz' => hz.2 (interior_subset hz')
  exact Set.disjoint_left.mpr fun _ hz hz' => hE hz' (hC hz)

theorem Collar.inner_cover (w : ℝ) : g.D w ⊆ g.C w ∪ (g.D w \ g.A w) := by
  intro z hz
  by_cases hA : z ∈ g.A w
  · exact Or.inl ((g.nested w).2.1 (subset_closure hA))
  · exact Or.inr ⟨hz,hA⟩

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2} {t : ℕ → ℝ}
    (r : Realization ρ ν.toMeasure μ π G (fun n => field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    (hi : Expands r) {w : ℝ} (hw : w ∈ Ioo (0:ℝ) 1)
    (hreg : ∀ i : Domain, w ∉ exceptional μ (g.region i))

local notation "Aₛ" => sites t alignedPose (g.A w)
local notation "Cₛ" => sites t alignedPose (g.C w)
local notation "Bₛ" => sites t alignedPose (g.B w)
local notation "Dₛ" => sites t alignedPose (g.D w)
local notation "digit[" k "," A "]" => fun n => table (block (k n) (A n))

include r hν hS ha hl hn ht he hi hw hreg in
set_option maxHeartbeats 2500000 in
theorem Collar.inner_digits :
    ∀ᶠ k in Rows.depth,
      Transports ρ ν.toMeasure μ π G digit[k,Dₛ] (J μ (g.D w)) ∧
      Transports ρ ν.toMeasure μ π G digit[k,Cₛ] (J μ (g.C w)) ∧
      Transports ρ ν.toMeasure μ π G digit[k,fun n => Dₛ n \ Aₛ n] (J μ (g.D w \ g.A w)) ∧
      Rows.Digits ρ ν μ π G (fun n => Cₛ n \ Aₛ n) k ∧
      Rows.Digits ρ ν μ π G (fun n => Dₛ n \ Bₛ n) k ∧
      Rows.Extraction ρ ν π G Aₛ Cₛ k := by
  have hD : Sweep.Window (g.D w) := g.region_window (.inl 0) w
  have hC : Sweep.Window (g.C w) := g.region_window (.inl 1) w
  have hA : Sweep.Window (g.A w) := g.A_window w
  have hB : Sweep.Window (g.B w) :=
    ⟨(g.B_closed w).measurableSet,hD.bounded.subset (subset_closure.trans (g.nested w).2.2.2.1)⟩
  have hD' : ∀ᶠ k in Rows.depth, Transports ρ ν.toMeasure μ π G digit[k,Dₛ] (J μ (g.D w)) :=
    Rows.transport_digits r (g.transports r hν hS ha hl hn ht he hi hw hreg (.inl 0))
  have hC' : ∀ᶠ k in Rows.depth, Transports ρ ν.toMeasure μ π G digit[k,Cₛ] (J μ (g.C w)) :=
    Rows.transport_digits r (g.transports r hν hS ha hl hn ht he hi hw hreg (.inl 1))
  have hDA := Rows.transport_digits r (g.transports r hν hS ha hl hn ht he hi hw hreg (.inl 3))
  change ∀ᶠ k in Rows.depth, Transports ρ ν.toMeasure μ π G
    digit[k,sites t alignedPose (g.D w \ g.A w)] (J μ (g.D w \ g.A w)) at hDA
  rw [aligned_diff hD hA t] at hDA
  have hCA := Rows.transport_digits r (g.transports r hν hS ha hl hn ht he hi hw hreg (.inl 2))
  change ∀ᶠ k in Rows.depth, Transports ρ ν.toMeasure μ π G
    digit[k,sites t alignedPose (g.C w \ g.A w)] (J μ (g.C w \ g.A w)) at hCA
  rw [aligned_diff hC hA t] at hCA
  have hDB := g.exterior_digits r hν hS ha hl hn ht he hi hw hreg
  change ∀ᶠ k in Rows.depth, Transports ρ ν.toMeasure μ π G
    digit[k,sites t alignedPose (g.D w \ g.B w)] (J μ (g.D w \ g.B w)) at hDB
  rw [aligned_diff hD hB t] at hDB
  have hExtract : ∀ᶠ k in Rows.depth, Rows.Extraction ρ ν π G Aₛ Cₛ k :=
    Rows.screened r hν hS ha hl hn ht he alignedPose_cell hA hC (g.C_open w) (g.nested w).2.1
      (g.tracks r hν hS ha hl hn ht he hi hw hreg (.inl 1))
  filter_upwards [hD',hC',hDA,hCA,hDB,hExtract] with k hDk hCk hDAk hCAk hDBk hEk
  exact ⟨hDk,hCk,hDAk,⟨_,hCAk⟩,⟨_,hDBk⟩,hEk⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Grid.Parameter
end
