module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint.Socket
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint.Swap

/-! Change only the isolated singletons of the moving set. The same row may contain frozen positions outside that set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint

open Finset Filter Network Network.Flow Acceleration
open Acceleration.Support (Fiber Space)
open Acceleration.Register (Packet Isolated anchor)
open Acceleration.Cluster (Scheme site castMap)
open Shield.Final.Frozen (Row points)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Function (update_self update_of_ne)
open Slot (Mass)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u r H δ : ℝ} {a m n : ℕ}
    {X Y : Finset Site} {D S T : Finset (Finset Site)} {i : Site}
    (η : Wide) {f : Row F u r → ℝ}

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000

open Shield.Final.Frozen (returnAt at_anchor Stable stable_reindex)
open Scaling.Selection.Letter.Period.Magnetic.Initial.Window (shrink)
open Network.Eliminate (low)

def place (F : Frame κ) (u r : ℝ) (i : Site) : Mass F u →L[ℝ] Space F u r {i} :=
  (Start.move F u r i).comp (Support.toSingle r)

theorem home_place (μ : Mass F u) : Bundle.home i (place F u r i μ) = μ := by
  rw [place,ContinuousLinearMap.comp_apply,Bundle.home_move,Support.toSlot_single]

theorem place_point (r : ℝ) (i : Site) (w : Slot.Local F u) :
    place F u r i (Slot.point η w) = Support.point η (Start.relocate i (Support.single r w)) := by
  rw [place,ContinuousLinearMap.comp_apply,Turn.single_point,Start.move_point]

theorem tested_place (hf : Shield.Final.Frozen.Test T f) (hi : ({i} : Finset Site) ∈ T) (x : Row F u r) :
    Tested (fun μ => f (Function.update x {i} (place F u r i μ))) := by
  obtain ⟨L,hL⟩ := hf.tested x _ hi
  simp only [hL]
  have hs : Stable (place F u r i) := (stable_reindex _ _).comp (stable_reindex _ _)
  exact hs ((N.eval _).flip L) ⟨L,fun _ => rfl⟩

def change (m : ℕ) (H : ℝ) (D : Finset (Finset Site)) (P : Mass F u →L[ℝ] Mass F u)
    (x : Row F u r) : Row F u r :=
  fun X => if h : X ∈ D ∧ Isolated m H D X then
    castMap (at_anchor h.2.1).symm (place F u r (anchor X))
      (P (returnAt F u r (at_anchor h.2.1) (x X))) else x X

theorem changed (hi : ({i} : Finset Site) ∈ D) (he : Isolated m H D {i})
    (P : Mass F u →L[ℝ] Mass F u) (x : Row F u r) :
    change m H D P x {i} = place F u r i (P (Bundle.home i (x {i}))) := by
  have aux (j : Site) (hj : ({i} : Finset Site) = {j}) :
      castMap hj.symm (place F u r j) (P (returnAt F u r hj (x {i}))) =
      place F u r i (P (Bundle.home i (x {i}))) := by
    obtain rfl := singleton_injective hj
    rfl
  rw [change,dite_eq_left ⟨hi,he⟩]
  exact aux _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint
end
