module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Terminal.Ball
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Terminal.Focus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Terminal.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Surface.Joint.Offset

/-! Attach all physical legs of the observed graph to the paid centers at their actual displayed scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct.Bead

open Finset Network Network.Flow
open Letter.Period.Magnetic
open Initial.Place (act)
open Mark.Tree (nodes mem_nodes)
open Spherical
open Spherical.Mixed (Graph)
open Critical (Spacing)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Acceleration.Cluster (Scheme)
open Frozen.Native (Sample Location frame center sizeAt)
open Frozen.Native.Anchor (Room)
open Fair (SlotIndex)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r H δ B : ℝ} {m j n : ℕ}
    {L : Finset SlotIndex} {M : Finset Site}
    {q : Sphere} (pole : Atlas.Space) (hz : ‖pole‖ = 1)
    (p : Sample F u r) {i : SlotIndex}

set_option maxHeartbeats 1200000

open Spherical.Atlas.Gap.Branch.Joint (Attached)
open Seed.Cap.Occupied.History (Cloud)
open Frozen.Native.Anchor (focus)

variable (g : Scheme F u r H δ m n) (hl : Location m j u r L M)
    {ℓ : ℕ} {s : Spacing} {v : Site} {b : Cloud}

local notation "q₀" => focus m j r s v
local notation "w₀" => focused m j ℓ s g.geometry.step v pole

include g hl in
theorem rows (ha : Holds (w₀) b L) :
    Attached b L (atom m j q₀ pole hz p) (cut m j r q₀) (fun i => i.2)
      (fun i y => Atlas.chart pole ((q₀).2.val • Frozen.Native.center m j r i y + (q₀).1)) (16*H) := by
  refine ⟨fun i _ => cut_pos m j g.geometry.step q₀ i,?_,fun _ _ _ _ => Atlas.chart_norm ..,?_⟩
  · intro i hi y hy
    have h := ha i hi y hy
    rw [focused_position ℓ s g.geometry.step v pole (hl.level i hi),
      focused_pitch ℓ s g.geometry.step v pole (hl.level i hi)] at h
    exact h
  intro i _ k
  exact near (m := m) (j := j) (q := q₀) (i := i) pole hz p g k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct.Bead
end
