module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree.Dilate

/-! The concentric ring is a legal old exterior in the coordinates
of the innermost input. The first radius leaves the entire local
cube inside its hole, uniformly in the packet length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube

open Network Network.Flow
open Slot (Room scale Local)
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic
open Initial.Place (Valid act)
open Mark (undo)

variable {κ : Type} {F : Frame κ} {u γ : ℝ} {η : Wide} {O : Family}
    (h : Room F u η γ) (n : ℕ)

def old (F : Frame κ) (n : ℕ) := Flow.ring (0,scale F n) n

include h in
theorem old_local : Slot.ValidLocal F u (old F n) := by
  let x : Local F u := Initial.Place.blank F u
  have hs := Slot.valid_arm h.fit h.upper x.property h.lower n
  refine ⟨legal_ring _ _ _ _,?_,?_⟩
  · cases n with
    | zero => exact fun i => Fin.elim0 i
    | succ n => exact fun _ => Slot.tuned_of_power F (Slot.scale_lattice F _)
  intro i
  have he := hs.2.2 (Fin.castAdd (Slot.shrinkBy (scale F (n+1)) x.val).1 i)
  have ht : (Slot.arm F n x.val).2 (Fin.castAdd (Slot.shrinkBy (scale F (n+1)) x.val).1 i) =
      (old F n).2 i := Fin.append_left (old F n).2 (Slot.shrinkBy (scale F (n+1)) x.val).2 i
  rwa [ht] at he

def inner (F : Frame κ) (n : ℕ) : Sphere := (0,scale F (n+1))

def surround (F : Frame κ) (n : ℕ) (O : Family) :=
  Placement.place (undo (inner F n)).1 (undo (inner F n)).2 (join O (old F n))

include h

theorem ring_away (i : Fin (old F n).1) :
    Away F u (act (undo (inner F n)) ((old F n).2 i)) := by
  left; right
  rw [Letter.Period.Magnetic.Recovery.moved_center,act,Placement.hole_shift,Item.hole_scale]
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    change QFTInfra.Foundation.radius ((scale F (n+1+1)).val⁻¹ • ((0 : Point 2)-0)) + 2*u ≤
      (scale F (n+1+1)).val⁻¹ * ((scale F (n+1)).val / F.protect)
    have hz : QFTInfra.Foundation.radius (0 : Point 2) = 0 := by
      simpa using (Network.Volume.dist_center 0 0).symm
    rw [sub_zero,smul_zero,hz,zero_add,Slot.scale_val,Slot.scale_val,inv_inv,
      pow_succ _ (n+1),← mul_div_assoc,mul_right_comm,
      mul_inv_cancel₀ (pow_pos F.ratio.property _).ne',one_mul]
    exact (show 2*u ≤ 1 by linarith only [h.upper]).trans ((one_le_div h.fit.pos).mpr h.fit.ratio_ge)

theorem surround_cover (ho : Cover F u O) : Cover F u (surround F n O) := by
  let w : Local F u := ⟨old F n,old_local h n⟩
  have hv : Valid F (join O (old F n)) := ho.join h.fit.one w
  have hp : (undo (inner F n)).2.val = F.period^(-(-((F.long*(n+1):ℕ):ℤ))) := by
    rw [zpow_neg,← Slot.scale_lattice]; rfl
  refine ⟨⟨Placement.legal_place _ _ hv.1,Placement.tuned_place _ _ hp hv.2⟩,fun i => ?_⟩
  change Away F u (act (undo (inner F n)) (Fin.append O.2 (old F n).2 i))
  cases i using Fin.addCases with
  | left j =>
    rw [Fin.append_left]
    apply (ho.away j).move
    change ‖(0 : Point 2)‖ + (scale F (n+1)).val*u ≤ u
    rw [norm_zero,zero_add]
    exact mul_le_of_le_one_left (by linarith only [h.lower]) (Slot.scale_le_one F _)
  | right j =>
    rw [Fin.append_right]
    exact ring_away h n j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube
end
