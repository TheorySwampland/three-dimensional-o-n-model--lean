module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Product.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Displace

/-! Describe a common exterior in the physical frame of each occupied cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior

open Network Network.Flow Finset Acceleration Calibration
open Slot (Room Mass scale)
open Letter.Period.Magnetic
open Initial.Place (Valid Invariant act)
open Initial (Tested)
open Placement (shift center_shift last_shift hole_shift)
open Mark.Tree (nodes mem_nodes nodes_join)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Layout)
open Symmetry.Cube (Away Cover probe)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v r s γ : ℝ} {η : Wide} {o : F.Tables}
    {X Y : Finset Site} {O : Family}

structure Separation (F : Frame κ) (v r : ℝ) (X : Finset Site) (O : Family) : Prop where
  valid : Valid F O
  away : ∀ z ∈ X, ∀ i, Away F v (Placement.shift (-(r • embed z)) (O.2 i))

theorem Separation.join (h : Separation F v r X O) (hA : 1 ≤ F.protect)
    (w : Fiber F v r X) : Valid F (Flow.join O w.val) := by
  refine ⟨Legal.join h.valid.1 w.property.1 ?_,Slot.tuned_join F h.valid.2 w.property.2.1⟩
  intro i j
  obtain ⟨z,hz,hj⟩ := w.property.2.2 j
  have hh := (h.away z hz i).free hA (y := Placement.shift (-(r • embed z)) (w.val.2 j)) (by
    rw [center_shift,last_shift,← sub_eq_add_neg]
    exact hj)
  simpa only [Free,Apart,Flow.Within,center_shift,last_shift,hole_shift,add_sub_add_right_eq_sub]
    using hh

theorem Separation.clear (h : Separation F v r X O) {q : Sphere} {z : Site} (hz : z ∈ X)
    (hs : ‖q.1 - r • embed z‖ + q.2.val < v) (i : Fin O.1) :
    Initial.Place.Clear F q (O.2 i) := by
  have he := (h.away z hz i).clear (q := (q.1-r • embed z,q.2)) hs
  simpa only [Initial.Place.Clear,center_shift,last_shift,hole_shift,← sub_eq_add_neg,
    sub_sub_sub_cancel_right] using he

theorem Separation.recenter (h : Separation F v r X O) {z : Site} (hz : z ∈ X) :
    Symmetry.Cube.Cover F v (Placement.translate (-(r • embed z)) O) := by
  refine ⟨⟨?_,?_⟩,h.away z hz⟩
  · intro i j hij
    change Free F.protect F.ratio.val (Placement.shift (-(r • embed z)) (O.2 i))
      (Placement.shift (-(r • embed z)) (O.2 j))
    simpa only [Free,Apart,Flow.Within,center_shift,last_shift,hole_shift,add_sub_add_right_eq_sub]
      using h.valid.1 hij
  intro i
  change F.period ^ F.octave (Placement.shift (-(r • embed z)) (O.2 i)).first =
    (Placement.shift (-(r • embed z)) (O.2 i)).first
  rw [Placement.first_shift]
  exact h.valid.2 i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior
end
