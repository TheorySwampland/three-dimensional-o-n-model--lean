module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Bin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Portion

/-! A cell acts on the observed critical plane by the ordinary
indicator of the corresponding lattice event. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs.Bin

open Split (Mask separate)
open Cross.Plane (State value agrees measured)
open CenterPlane (observed observed_le measurable_observed)
open Disk.Cone (part part_ae)

variable {S : Mask h} {J : Type} (b : Bin S J) (j : J)

def cell : Set (Config (Patch h)) := (separate S) ⁻¹' {p | b.label p = j}

theorem cell_measurable : MeasurableSet (b.cell j) :=
  (b.measurable j).preimage (separate S).continuous.measurable

def event : Set (SpinConfiguration 2) := coord h ⁻¹' b.cell j

theorem coord_depends (h : ℕ) : DependsOn (coord h) (plane 0) :=
  fun _ _ he => funext fun i => he i.val (Finset.mem_filter.mp i.property).2

theorem observed_event : MeasurableSet[observed 2 (plane 0)] (b.event j) :=
  measurable_observed (coord h).continuous.measurable (coord_depends h) (b.cell_measurable j)

theorem event_measurable : MeasurableSet (b.event j) :=
  observed_le _ _ _ (b.observed_event j)

def gate (x : State) : State :=
  ⟨part (b.event_measurable j) (Cross.Plane.embed x),
    mem_lpMeas_iff_aestronglyMeasurable.mpr
      ⟨(b.event j).indicator (value x),((measured x).indicator (b.observed_event j)).stronglyMeasurable,
        (part_ae _ _).trans (agrees x).indicator⟩⟩

theorem gate_ae (x : State) :
    value (b.gate j x) =ᵐ[vacuum] (b.event j).indicator (value x) :=
  (agrees _).symm.trans ((part_ae (b.event_measurable j) _).trans (agrees x).indicator)

theorem gate_inner (x y : State) :
    ⟪b.gate j x,y⟫_ℝ = ⟪x,b.gate j y⟫_ℝ := by
  rw [← Cross.Plane.embed.inner_map_map,← Cross.Plane.embed.inner_map_map x,L2.inner_def,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [part_ae (b.event_measurable j) (Cross.Plane.embed x),
    part_ae (b.event_measurable j) (Cross.Plane.embed y)] with σ hx hy
  change ⟪part (b.event_measurable j) (Cross.Plane.embed x) σ,Cross.Plane.embed y σ⟫_ℝ =
    ⟪Cross.Plane.embed x σ,part (b.event_measurable j) (Cross.Plane.embed y) σ⟫_ℝ
  rw [hx,hy]
  by_cases he : σ ∈ b.event j <;> simp [he]

end Gibbs.Bin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
