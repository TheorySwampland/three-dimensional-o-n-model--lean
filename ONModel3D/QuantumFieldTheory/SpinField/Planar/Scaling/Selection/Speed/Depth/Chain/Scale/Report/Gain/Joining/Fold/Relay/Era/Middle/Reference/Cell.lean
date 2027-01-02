module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Tile.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Ratio.Axis
import Mathlib.Tactic.Abel

/-! A translated unit pair starts exactly at its measured integer site. Both lattice labels and the rounding of the new sensor are taken relative to the same origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Reference

set_option maxHeartbeats 1300000
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1536

open Critical Network
open Network.Flow (Frame Sphere Tuning)
open Network.Flow.Mark (Book Space Leg token)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed nearest nearest_add)
open Lag.Puncture
open Density.Graph
open WordJet (Direction)
open scoped Topology Classical

variable {κ : Type} {F : Frame κ} {t : F.Tone}
    {d r : Spacing} {z : Site} {x : Point 2} {j : ℕ}

def anchor (t : F.Tone) (j : ℕ) (z : Site) :=
  Limb.origin t + (Signal.step F j).val • embed z

theorem address (t : F.Tone) (j : ℕ) (z : Site) (x : Point 2) :
    Tile.address (Signal.step F j).val (Limb.origin t) (anchor t j z + x) =
      z + Tile.address (Signal.step F j).val 0 x := by
  have h : anchor t j z + x - Limb.origin t = x + (Signal.step F j).val • embed z := by
    unfold anchor
    abel
  rw [Tile.address,Tile.address,h,sub_zero,smul_add,inv_smul_smul₀ (Signal.step F j).property.ne',
    nearest_add,add_comm]

theorem translated (d : Spacing) (z : Site) (x : Point 2) :
    Collision.cell d (d.val • embed z + x) = z + Collision.cell d x := by
  funext i
  change ⌊(d.val*(z i:ℝ)+x i)/d.val⌋ = z i + ⌊x i/d.val⌋
  rw [add_div,mul_div_cancel_left₀ _ d.property.ne',Int.floor_intCast_add]

theorem horizontal (d r : Spacing) :
    Collision.cell d (Tile.axis r.val) = Survey.axis ⌊r.val/d.val⌋₊ := by
  funext i
  change ⌊Tile.axis r.val i / d.val⌋ = Survey.axis ⌊r.val/d.val⌋₊ i
  by_cases h : i = 0
  · subst i
    rw [Tile.axis,Survey.axis,Pi.single_eq_same,Pi.single_eq_same]
    exact (Int.natCast_floor_eq_floor (div_nonneg r.property.le d.property.le)).symm
  rw [Tile.axis,Survey.axis,Pi.single_eq_of_ne h,Pi.single_eq_of_ne h,zero_div,Int.floor_zero]

theorem place_first (t : F.Tone) (j : ℕ) (z : Site) (u : Spacing) (i : Fin 2) :
    Limb.lattice (Signal.step F j) (Limb.origin t) (anchor t j z,u,i) =
      (z,⌊u.val/(Signal.step F j).val⌋₊,i) := by
  change (Collision.cell _ (anchor t j z - Limb.origin t),_,_) = _
  rw [anchor,add_sub_cancel_left]
  have h := translated (Signal.step F j) z 0
  rw [add_zero,Ratio.zero,add_zero] at h
  rw [h]

theorem place_second (t : F.Tone) (j : ℕ) (z : Site) (r u : Spacing) (i : Fin 2) :
    Limb.lattice (Signal.step F j) (Limb.origin t) (anchor t j z + Tile.axis r.val,u,i) =
      (z + Survey.axis ⌊r.val/(Signal.step F j).val⌋₊,⌊u.val/(Signal.step F j).val⌋₊,i) := by
  change (Collision.cell _ (anchor t j z + Tile.axis r.val - Limb.origin t),_,_) = _
  rw [anchor,add_assoc,add_sub_cancel_left,translated,horizontal]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Reference
end
