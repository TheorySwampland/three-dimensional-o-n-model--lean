module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Locality.Bundle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.District
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! When the insertion lies outside the starting annulus, its support is on the exterior side of every original observation gate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Locality

open Critical Filter Finset Real TreeJet
open Reference (Channel)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Relay.Layout (Placed domain size)
open Survey (extentBox thickness)
open scoped Classical Topology

variable {m C N j g n₀ : ℕ}

variable {A : Type} [Fintype A] {K : Channel (width m) A}
    {w : List Signal.Mark} {c : Site}

theorem distant (h : Expense.Record K g j w) (hc : (start m j:ℝ) ≤ ‖c‖)
    (i : Survey.Index w) : Puncture.distant g c (w.get i) := by
  have hp : (w.get i).1 ∈ Survey.sites K (Survey.shell m g (thickness 4 j)) w :=
    Survey.included _ _ _ i (by simp [Survey.support])
  have hd : (w.get i).2.1 ≤ extentBox m j :=
    (h.upper i).trans (Nat.mul_le_mul_right _ (by omega))
  have hv := mem_box_norm.mp (h.parcel.inside hp)
  unfold Puncture.distant
  refine le_trans ?_ (le_mul_of_one_le_left (norm_nonneg _)
    (Nat.one_le_cast.mpr h.positive))
  rw [start,Nat.cast_mul,Nat.cast_ofNat] at hc
  linarith only [hc,hv,Nat.cast_le (α := ℝ) |>.mpr hd,Nat.cast_nonneg (α := ℝ) (extentBox m j),
    norm_le_norm_sub_add c (w.get i).1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Locality
end
