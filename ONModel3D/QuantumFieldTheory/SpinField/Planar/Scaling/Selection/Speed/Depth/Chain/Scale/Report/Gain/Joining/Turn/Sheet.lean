module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Flat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Project

/-! The signed sector is closed for all normal observations, both on singletons and on complete finite supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn


open Network Network.Flow
open Slot (Local Mass)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Acceleration
open Calibration.Symmetry
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r : ℝ} {X Y : Finset Site}
    {η : Wide} {g : Group3}

open Acceleration.Bundle (Sheet flat get)
open Eliminate (low)
open Letter.Packet.Field.Annulus.Symmetry (fixed)
open Critical

variable (F : Frame κ) (u r A : ℝ) (η : Wide)
local notation "E" => Mass F u

def singles : AddSubgroup (Sheet Site E) where
  carrier := {x | x ∈ flat Site E ∧ ∀ i, Fixed η (x i)}
  zero_mem' := by
    refine ⟨(flat Site E).zero_mem,fun i g => ?_⟩
    change Same η (Cube.push g (0 : E)) 0
    rw [map_zero]
    exact .refl _
  add_mem' := by
    intro x y hx hy
    refine ⟨(flat Site E).add_mem hx.1 hy.1,fun i g => ?_⟩
    change Same η (Cube.push g (x i + y i)) (x i + y i)
    rw [map_add]
    exact (hx.2 i g).add (hy.2 i g)
  neg_mem' := by
    intro x hx
    refine ⟨(flat Site E).neg_mem hx.1,fun i g => ?_⟩
    change Same η (Cube.push g (-(x i))) (-(x i))
    rw [map_neg]
    simpa only [neg_one_smul] using (hx.2 i g).smul (-1)

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
def activities : AddSubgroup (Bundle.Activity F u r) where
  carrier := {x | x ∈ Bundle.homogeneous F u r A ∧ Balanced η A x}
  zero_mem' := by
    refine ⟨(Bundle.homogeneous F u r A).zero_mem,fun g X Y _ => ?_⟩
    rw [ContinuousLinearMap.map_zero,ContinuousLinearMap.map_zero]
    exact paired_zero
  add_mem' := by
    intro x y hx hy
    refine ⟨(Bundle.homogeneous F u r A).add_mem hx.1 hy.1,fun g X Y e => ?_⟩
    rw [ContinuousLinearMap.map_add,ContinuousLinearMap.map_add]
    exact (hx.2 g X Y e).add (hy.2 g X Y e)
  neg_mem' := by
    intro x hx
    refine ⟨(Bundle.homogeneous F u r A).neg_mem hx.1,fun g X Y e => ?_⟩
    rw [ContinuousLinearMap.map_neg,ContinuousLinearMap.map_neg]
    simpa only [neg_one_smul] using (hx.2 g X Y e).smul (-1)

theorem activities_closed :
    IsClosed (activities F u r A η : Set (Bundle.Activity F u r)) := by
  change IsClosed ((Bundle.homogeneous F u r A : Set (Bundle.Activity F u r)) ∩
    {x | Balanced η A x})
  refine (Bundle.homogeneous_closed (F := F) (u := u) (r := r) (A := A)).inter ?_
  simp only [Balanced,Paired,Set.ofPred_forall]
  refine isClosed_iInter fun g => isClosed_iInter fun X => isClosed_iInter fun Y =>
    isClosed_iInter fun _ => isClosed_iInter fun L => isClosed_iInter fun R =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
  exact isClosed_eq (L.continuous.comp (Bundle.view F u r A X).continuous)
    (R.continuous.comp (Bundle.view F u r A Y).continuous)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
