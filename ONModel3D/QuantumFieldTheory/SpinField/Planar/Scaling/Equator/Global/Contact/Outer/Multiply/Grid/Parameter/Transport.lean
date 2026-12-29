module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Grid.Parameter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Extraction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Magnetic.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Aligned.Limits
import Mathlib.Tactic.FinCases

/-! Each regular window transports the original aligned spin record to
its footprint. The exterior predictions are strongly continuous at the
same regular parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Grid.Parameter

open Filter MeasureTheory Set Critical StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane.Bridge (Config)
open Entry.Reveal (seen)
open NonGaussian (betaChi)
open Recovery.Plane (Realization Transports)
open Recovery.Plane.Contact (sampledInformation exceptional)
open Recovery.Plane.Contact.Interior (Expands)
open Recovery.Plane.Footprint (J)
open Recovery.Strong.Mesh (field)
open UniqueCFT.Entropy.Kosaki (lpMeas_mono)
open Scaling.Equator.Loop.Time.Lower.Contact (squareUnion_window)
open scoped Topology

variable {K E : Set ℂ} (g : Collar K E)

theorem Collar.region_window (i : Domain) (w : ℝ) : Sweep.Window (g.region i w) := by
  have hC : Sweep.Window (g.C w) := squareUnion_window _ _
  have hD : Sweep.Window (g.D w) := squareUnion_window _ _
  have hA : Sweep.Window (g.A w) :=
    ⟨(g.A_closed w).measurableSet,(squareUnion_window g.centers (g.innerRadius w)).bounded.closure⟩
  have hB : Sweep.Window (g.B w) :=
    ⟨(g.B_closed w).measurableSet,(squareUnion_window g.centers (g.bufferRadius w)).bounded.closure⟩
  rcases i with i|⟨m,n,s,i⟩
  · fin_cases i
    · exact hD
    · exact hC
    · exact hC.sdiff hA
    · exact hD.sdiff hA
    · exact hD.sdiff hB
  · fin_cases i
    · exact panels_window _ _ _
    · exact (panels_window _ _ _).sdiff (tiles_window _ _ _)
    · exact hD.sdiff (tiles_window _ _ _)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2} {t : ℕ → ℝ}
    (r : Realization ρ ν.toMeasure μ π G (fun n => field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
include r hν hS ha hl hn in
/-- Strong transport at the exact aligned sites of each region. -/
theorem Collar.transports (_ht : Tendsto t atTop atTop)
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹) (hi : Expands r)
    {w : ℝ} (hw : w ∈ Ioo (0:ℝ) 1) (hreg : ∀ i : Domain, w ∉ exceptional μ (g.region i))
    (i : Domain) :
    Transports ρ ν.toMeasure μ π G (fun n => seen ↑(sites t alignedPose (g.region i w) n))
      (J μ (g.region i w)) := by
  rw [← show (fun n => sampledInformation (a n) (g.region i w)) =
    (fun n => seen ↑(sites t alignedPose (g.region i w) n)) from
      funext (sampledInformation_aligned he (g.region_window i w))]
  refine Recovery.Plane.Contact.transport r hν hS ha hl hn
    (fun n => Recovery.Cell.information_le _) (hreg i) (fun s _ => g.region_open i s) ?_ ?_
  · intro s hs c δ hδ hc x hx hb
    obtain ⟨f,hf,hlim⟩ := Recovery.Plane.Contact.interior r hi (g.region_open i s) c δ hδ hc x hx hb
    refine ⟨f,fun n => lpMeas_mono ρ (MeasurableSpace.comap_mono ?_) (hf n),hlim⟩
    exact sampledInformation_mono (a n) (g.region_mono i hs.le)
  intro s hs
  obtain ⟨e,he',hclose⟩ := g.region_buffer i hw hs
  exact Recovery.Plane.Footprint.Exterior.limit r hν hS ha hl hn he' (g.region_open i s) hclose

include r hν hS ha hl hn in
theorem Collar.tracks (ht : Tendsto t atTop atTop)
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹) (hi : Expands r)
    {w : ℝ} (hw : w ∈ Ioo (0:ℝ) 1) (hreg : ∀ i : Domain, w ∉ exceptional μ (g.region i))
    (i : Domain) : Rows.Tracks ρ ν μ π G (sites t alignedPose (g.region i w)) :=
  ⟨_,g.transports r hν hS ha hl hn ht he hi hw hreg i⟩

theorem Collar.exterior_projection_continuous (μ : FieldLaw 2) {w : ℝ}
    (hreg : ∀ i : Domain, w ∉ exceptional μ (g.region i)) (x : Lp ℝ 2 μ.toMeasure) :
    ContinuousAt (fun s => (Recovery.Plane.Contact.window μ (fun u => g.D u \ g.B u) s).starProjection x) w := by
  have h : w ∉ exceptional μ (fun u => g.D u \ g.B u) := hreg (.inl 4)
  exact (Classical.byContradiction h) x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Grid.Parameter
end
