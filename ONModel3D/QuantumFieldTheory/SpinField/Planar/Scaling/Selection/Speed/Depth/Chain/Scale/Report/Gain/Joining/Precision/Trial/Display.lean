module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Transfers
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Array.Test

/-! Number the rectangular positions by the finite physical
layout. The external diagram stays fixed under any change in the
individual input measures. -/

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
open Letter.Period.Magnetic.Initial.Place (Invariant mixed)
open Letter.Period.Magnetic.Recovery (Exterior)
open Letter.Period.Magnetic.Recovery.Full (socket socket_exterior)
open Acceleration.Support (Space toSlot)
open Function (update update_self update_of_ne)

variable (θ : Wide) {V : Finset Site}
    (hA : 1 ≤ F.protect) (hu : (scale F ℓ).val/2 < 1/2)
    (o : F.Tables)
local notation "E" => Space F (r/2) r {0}
variable (hv : v < 1/2) (L : Layout F ((scale F ℓ).val/2) v V.card)
    {W : Flow.Family}
variable (R : Mass F v →L[ℝ] ℝ)

def display : ContinuousMultilinearMap ℝ (fun _ : ↥V => E) ℝ :=
  let A := (L.product θ hA hu).compContinuousLinearMap (fun _ => toSlot r)
  R.compContinuousMultilinearMap
    (ContinuousMultilinearMap.domDomCongr V.equivFin.symm A)

theorem display_at (Y : ↥V → E) (x : ↥V) (a : E) :
    (display ℓ θ hA hu L R).toContinuousLinearMap Y x a =
      R (L.product θ hA hu (Function.update
        (toSlot r ∘ Y ∘ V.equivFin.symm) (V.equivFin x) (toSlot r a))) := by
  change R (L.product θ hA hu (fun j => toSlot r
    (Function.update Y x a (V.equivFin.symm j)))) = _
  refine congrArg R (congrArg (L.product θ hA hu) ?_)
  funext i
  by_cases hx : i = V.equivFin x
  · subst i; simp
  rw [Function.update_of_ne hx,Function.update_of_ne (fun e => hx (V.equivFin.symm_apply_eq.mp e))]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child
end
