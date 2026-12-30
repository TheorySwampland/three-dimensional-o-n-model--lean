module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Bridge.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Label.Volume.Close
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Label.Volume.Limit

/-! At fixed digit depth the thermal sample converges to the free row
in every trace test, with the volume chosen before the exterior depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge.Label

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open UniqueCFT.Entropy
open Equator.Contact.Outer.Channel (Close)
open Equator.Contact.Outer.Label.Volume (iterated eventually_close_of_tendsto)
open scoped Topology

local notation "Pattern" => UniqueCFT.Entropy.Pattern

variable (β : Length.Band) {s t R : Finset Equator.Plane.Bit}

theorem fixed_entry (n : ℕ) (x y : Pattern R) :
    Tendsto (fun m => reduction (Equator.Plane.data (sample β n)) R
      (Equator.Plane.block m (Equator.Plane.layer n) \ R) x y) atTop
      (𝓝 (localState (Equator.Plane.data (sample β n)) R x y)) := by
  let q := Equator.Plane.data (sample β n)
  refine ((tendsto_reduction_apply q x y).comp (Equator.Plane.Limit.exhaust (Equator.Plane.layer n))).congr' ?_
  refine Eventually.of_forall fun m => ?_
  have hB : Equator.Plane.block m (Equator.Plane.layer n) ⊆ Equator.Plane.block m (Equator.Plane.layer m ∪ Equator.Plane.layer n) :=
    Equator.Plane.block_mono le_rfl Finset.subset_union_right
  have hfreeze : ∀ᵐ σ ∂q.toMeasure,
      ∀ i ∈ (Equator.Plane.block m (Equator.Plane.layer m ∪ Equator.Plane.layer n) \ R) \
        (Equator.Plane.block m (Equator.Plane.layer n) \ R), σ i = Equator.Plane.word PhaseDiagram.XY.aligned i := by
    filter_upwards [outside β n] with σ hσ i hi
    apply hσ
    intro hx
    have hi' := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1
    exact (Finset.mem_sdiff.mp hi).2
      (Finset.mem_sdiff.mpr
        ⟨Equator.Plane.mem_block.mpr ⟨hx,(Equator.Plane.mem_block.mp hi'.1).2⟩,hi'.2⟩)
  exact congrArg (fun M => M x y)
    (Equator.Plane.Limit.frozen_reduction (sdiff_le_sdiff_right hB) hfreeze R)

set_option maxHeartbeats 800000 in
private theorem joint (hd : Disjoint s t) :
    Tendsto (fun i : ℕ × ℕ => Mutual.finiteJoint (Equator.Plane.data (sample β i.1))
      (Equator.Plane.block i.2 (Equator.Plane.layer i.1)) hd)
      ((atTop : Filter ℕ).curry atTop)
      (𝓝 (Mutual.localJoint (Equator.Plane.data (XY.freeState β)) hd)) := by
  refine tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr fun y => ?_
  let x' := (split hd rfl).symm x
  let y' := (split hd rfl).symm y
  refine iterated (g := fun n => localState (Equator.Plane.data (sample β n)) (s ∪ t) x' y') ?_
    (Surface.Bridge.entry_limit β x' y')
  exact Eventually.of_forall fun n => fixed_entry β n x' y'

theorem close (hd : Disjoint s t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i : ℕ × ℕ in (atTop : Filter ℕ).curry atTop,
      Close ε (Mutual.finiteJoint (Equator.Plane.data (sample β i.1))
        (Equator.Plane.block i.2 (Equator.Plane.layer i.1)) hd)
        (Mutual.localJoint (Equator.Plane.data (XY.freeState β)) hd) :=
  eventually_close_of_tendsto (joint β hd) hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge.Label
end
