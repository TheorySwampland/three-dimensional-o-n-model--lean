module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Overlap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Event

/-! Observation of two plane events is their ordinary intersection.
On the vacuum its overlap is the squared norm. -/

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

namespace Gibbs

open Cross.Plane (State value agrees measured)
open CenterPlane (observed observed_le observed_mono measurable_observed)
open Disk.Cone (part part_ae)

variable {s t : Set (SpinConfiguration 2)}
  (hs : MeasurableSet[observed 2 (plane 0)] s)
  (ht : MeasurableSet[observed 2 (plane 0)] t)

def restrict (x : State) : State :=
  ⟨part (observed_le _ _ _ hs) (Cross.Plane.embed x),
    mem_lpMeas_iff_aestronglyMeasurable.mpr
      ⟨s.indicator (value x),((measured x).indicator hs).stronglyMeasurable,
        (part_ae _ _).trans (agrees x).indicator⟩⟩

theorem restrict_ae (x : State) :
    value (restrict hs x) =ᵐ[vacuum] s.indicator (value x) :=
  (agrees _).symm.trans ((part_ae (observed_le _ _ _ hs) _).trans (agrees x).indicator)

theorem restrict_inter (x : State) : restrict (hs.inter ht) x = restrict ht (restrict hs x) := by
  apply Cross.Plane.embed.injective
  apply Lp.ext
  filter_upwards [agrees (restrict (hs.inter ht) x),agrees (restrict ht (restrict hs x)),
    restrict_ae (hs.inter ht) x,(restrict_ae ht (restrict hs x)).trans (restrict_ae hs x).indicator]
    with σ ha hb hc hd
  rw [ha,hb,hc,hd]
  by_cases h₁ : σ ∈ s <;> by_cases h₂ : σ ∈ t <;> simp [h₁,h₂]

theorem restrict_overlap :
    ⟪restrict hs origin,origin⟫_ℝ = ‖restrict hs origin‖^2 := by
  rw [← real_inner_self_eq_norm_sq,Disk.pairing,Disk.pairing]
  refine integral_congr_ae ?_
  filter_upwards [restrict_ae hs origin] with σ he
  rw [he]
  by_cases hm : σ ∈ s <;> simp [hm]

theorem observed_cell {E : Set (Config (Patch h))} (he : MeasurableSet E) :
    MeasurableSet[observed 2 (plane 0)] (coord h ⁻¹' E) :=
  measurable_observed (coord h).continuous.measurable (Bin.coord_depends h) he

theorem exterior_observed (ht : MeasurableSet[observed 2 (exterior h)] t) :
    MeasurableSet[observed 2 (plane 0)] t :=
  observed_mono (show exterior h ⊆ plane 0 from fun _ hu => hu.1) _ ht

theorem restrict_cell (S : Split.Mask h) {E : Set (Config (Patch h))} (he : MeasurableSet E)
    (x : State) : restrict (observed_cell he) x = (Bin.splitEvent S he).gate 0 x := by
  apply Cross.Plane.embed.injective
  apply Lp.ext
  let b := Bin.splitEvent S he
  filter_upwards [agrees (restrict (observed_cell he) x),agrees (b.gate 0 x),
    restrict_ae (observed_cell he) x,b.gate_ae 0 x] with σ ha hb hc hd
  rw [ha,hb,hc,hd]
  unfold b
  rw [Bin.event_zero]

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
