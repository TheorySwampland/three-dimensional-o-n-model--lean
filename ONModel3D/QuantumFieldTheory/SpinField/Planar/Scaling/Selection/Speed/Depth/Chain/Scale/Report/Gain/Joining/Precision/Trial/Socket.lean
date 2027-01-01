module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Reduction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Socket
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Place.Change

/-! An insertion at a single occupied position is tested by
the exterior in its own affine frame. Both tests are normal in
the varying mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child

open Finset Network Network.Flow
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Packing (Grid gap_lower)
open Letter.Period.Magnetic.Report (center site site_inj Grading mesh_pos center_gap)
open Network.Flow.Slot (scale scale_lattice scale_le_one Mass)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Match.Stair (norm_point)
open Recovery.Letter (Word)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v : ℝ} {n m : ℕ}
    (ℓ : ℕ)
local notation "r" => Subtype.val (scale F ℓ)
open Letter.Period.Magnetic.Initial (Separate Tested product_tested)
open Letter.Period.Magnetic.Initial.Window (shrink reduced shrink_point shrink_tested)
open Letter.Period.Magnetic.Recovery.Seed (separate_eq product_normal)
open Letter.Period.Magnetic.Placement (place)
open Function (update update_self update_of_ne)
variable {θ : Wide} (hA : 1 ≤ F.protect) (hu : u < 1/2)
    (L T : Layout F u v n)
open Letter.Period.Magnetic.Initial (projected)
open Letter.Period.Magnetic.Initial.Place (Invariant mixed Substitute)
open Letter.Period.Magnetic.Recovery (Exterior)
open Letter.Period.Magnetic.Recovery.Full (socket socket_nodes socket_exterior socket_remote)
variable {W : Flow.Family} (hw : Exterior F v W) (hv : v < 1/2)
    (o : F.Tables) (hi : Invariant F (Flow.value F.cost F.period_pos o θ.width))
local notation "pair" => Slot.pairing hA hv θ W o (F.slice o θ.width)
local notation "innerPair" => Slot.pairing hA hu θ

include hw hi

theorem one_input (j : Fin n) (x : Fin n → Slot.Local F u) (M : Mass F u) :
    pair (L.product θ hA hu (Function.update (Slot.point θ ∘ x) j M)) =
      innerPair (socket L x j W) o (F.slice o θ.width) M := by
  have hl := product_tested L θ hA hu (Slot.point θ ∘ x) j
    (Slot.readAt hA hv θ W o (F.slice o θ.width))
  have hr : Tested (innerPair (socket L x j W) o (F.slice o θ.width)) := ⟨_,fun _ => rfl⟩
  refine congrFun (hl.ext_point θ hr ?_) M
  intro w
  have he : Function.update (Slot.point θ ∘ x) j (Slot.point θ w) =
      fun i => Slot.point θ (Function.update x j w i) := by
    funext i
    by_cases hi : i = j <;> simp [hi]
  change pair (L.product θ hA hu _) = _
  rw [he,L.product_point,Slot.pairing_point,Slot.pairing_point,F.put_slice]
  exact (hi _ _ _ ((socket_exterior L x j hA hw).join hA w)
    (hw.join hA _) (socket_nodes L x j W w)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child
end
