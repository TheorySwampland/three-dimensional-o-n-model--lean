module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Letter.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Change.Distance
import Mathlib.Tactic.Ring

/-! Geometry of all the testing volumes of the local letter criterion.
The largest free graph needed around a coarse reading stays in the
same testing volume even at a corner of the three-neighborhood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Draw

open MeasureTheory StatisticalMechanics
open Scaling.Equator.Window.Ramp.Budget.Trial.Relay (FreeExterior)
open Scaling.Equator.Window.Prediction (gap gap_le move_inside)
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Band.Tree (combine width_combine)
open Letter.Change (free)

theorem reference {i v : Site} (o : Site) (L : ℕ) (hi : i ∈ move v (box 3)) :
    FreeExterior (free o L v) (move (center o L i) (box (17*width L))) := by
  refine FreeExterior.finite (move_inside ?_) _
  rw [center_gap]
  have h := Nat.mul_le_mul_left (width L) (gap_le.mpr hi)
  omega

theorem coarse_reference {i v : Site} (o : Site) (l m : ℕ) (hi : i ∈ move v (box 3)) :
    FreeExterior (free o (combine m l) v)
      (move (center o (combine m l) i) (box (3*width m*l))) := by
  refine (reference o _ hi).mono (move_inside ?_)
  rw [Scaling.Equator.Window.Prediction.gap_self,zero_add,width_combine,
    mul_assoc,mul_comm (width m) l]
  have h := Nat.mul_le_mul_right (width m) (show l ≤ width l by unfold width; omega)
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Draw
end
