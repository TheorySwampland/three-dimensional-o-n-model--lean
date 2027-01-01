module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Realize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Narrow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coordinate.Atom

/-! Identify every intermediate arm and the translated terminal
arm with the graph obtained by growing its initial label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling

open Network Network.Flow
open Registration
open Registration.Arm (Anchor)
open Atlas (Cell Space)
open MarkStep.Top (Bonds)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Initial (Tested)
open Footprint (realize)
open Calibration.High (Supply)
open Network.Flow.Slot (Mass Local)
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Network.Eliminate (low)
open scoped Classical

variable {κ : Type} {F F' : Frame κ} {M : Model F}
    {δ K u τ : ℝ} {t : Spacing} {n m b : ℕ}
    (h : Patch.Link M K τ t n b m) (x : Cell (n*b))

local notation "ε" => (1/((n*b:ℕ):ℝ))
local notation "σ" => (1/(n:ℝ))
local notation "parent" => Cell.parent h.pos x
local notation "shift" => Band.shift K parent x
local notation "old" => Unroll.pitch h 0
local notation "new" => h.scale.pitch h.geometry


theorem step (hr : F.ratio.val = F'.ratio.val) {v : Space} (z : Anchor v)
    (i j : ℕ) (y : Flow.Family) :
    realize z (Unroll.pitch h (i+j+1)) (Slot.arm F' j y) =
      Unroll.current h z i j (realize z (Unroll.pitch h i) y) := by
  refine placed_arm F' z j ?_ ?_ y
  · rw [show i+j+1 = i+(j+1) by omega,Unroll.progress,hr]
  rw [Unroll.old,hr]

theorem pitch_zero :
    old = (h.scale.down h.geometry h.steps h.pos).pitch h.geometry := by
  apply Subtype.ext
  change K*(F.ratio.val^0*ε) = K*ε
  rw [pow_zero,one_mul]

theorem pitch_last : new = Unroll.pitch h (m+1) :=
  Subtype.ext (Unroll.total h).symm

include h in
theorem short_shift (hK : 24 ≤ K) : ‖shift‖ ≤ 1/6 := by
  obtain ⟨⟨v,j⟩,rfl⟩ := (Cell.split n b).surjective x
  change ‖Band.shift K (Cell.parent h.pos (v.child j)) (v.child j)‖ ≤ _
  rw [Cell.parent_child]
  exact Band.shift_le hK v j

theorem output (hr : F.ratio.val = F'.ratio.val) {i j : ℕ} (he : i+j=m)
    (y : Flow.Family) :
    realize (Anchor.cell parent) new (Placement.translate shift (Slot.arm F' j y)) =
      Unroll.current h (Anchor.cell x) i j (realize (Anchor.cell x) (Unroll.pitch h i) y) := by
  have hp : (Anchor.cell parent).pole = (Anchor.cell x).pole :=
    congrArg Atlas.Face.normal (parent_face h.pos x)
  rw [translated_realize (Anchor.cell x) (Anchor.cell parent) hp
    (center h.scale.pos h.geometry.pos parent x),pitch_last h,← show i+j+1=m+1 by omega]
  exact step h hr (Anchor.cell x) i j y

end Coupling

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
