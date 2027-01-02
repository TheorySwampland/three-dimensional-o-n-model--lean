module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest.Shell
import Mathlib.Tactic.Linarith

/-! The first inner annulus of a centered spot reads exactly the given gap. Its protection is the same shell used in the array estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Finset MeasureTheory
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Letter.Packet.Field.Annulus (band)
open Recovery.Strong.Magnetic (info info_le)
open Chain.Scale.Report.Gain.Joining
open Precision.Circuit.Prune
open Real (exp)
open scoped Classical

variable {t : ℝ}

open Critical.Interaction (radius)

def gapSpot (ht : 100 ≤ t) (x : Point 2) (r : Spacing) : Spot where
  x := x
  y := x
  r := ⟨t*r.val/64,div_pos (mul_pos (by linarith only [ht]) r.property) (by norm_num)⟩
  R := t*r.val
  color := 0
  large := by
    change 64*(t*r.val/64) ≤ t*r.val
    linarith
  near := by simpa [radius] using (mul_pos (by linarith only [ht] : 0 < t) r.property).le

def gapRing (x : Point 2) (r : Spacing) : Nest.Ring :=
  ⟨x,10*r.val,mul_pos (by norm_num) r.property⟩

theorem gapSpot_size (ht : 100 ≤ t) (x : Point 2) (r : Spacing) :
    (gapSpot ht x r).size t 1 = r.val := by
  change (t*r.val)/t^1 = r.val
  rw [pow_one,mul_div_cancel_left₀ _ (by linarith only [ht] : t ≠ 0)]

theorem gapSpot_strip (ht : 100 ≤ t) (x : Point 2) (r : Spacing) :
    band x r.val ⊆ strip x ((gapSpot ht x r).size t 1) := by
  have hs := (gapSpot ht x r).strip_contains (by linarith only [ht] : 4 ≤ t) 1
  rw [Spot.shell,gapSpot_size] at hs
  rw [gapSpot_size]
  exact hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
