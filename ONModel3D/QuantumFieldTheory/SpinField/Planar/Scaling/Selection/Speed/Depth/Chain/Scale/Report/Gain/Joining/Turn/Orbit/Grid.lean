module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Orbit.Space
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Forward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Grid

/-! The single-cell rows intertwine signed rotations when the children are permuted by the corresponding digit action. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn

open Network Network.Flow Acceleration
open Slot (Mass)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site point_linear)
open Calibration.Symmetry
open Support (Space Fiber)
open Acceleration.Bundle (Activity Sheet)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r A : ℝ} {X Y : Finset Site}
    {η θ : Wide} {g : Group3}

open Letter.Period.Magnetic.Packing (Grid)
open Recovery.Letter.Restart.Symmetry (site_add digit)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Lag (Collar)
variable {l m a : ℕ} {δ γ : ℝ} (h : Slot.Room F u η γ) (w : Collar F u r δ a)

theorem paired_grid (g : Group3) {v z : Grid l → Mass F u}
    (hv : ∀ i, Same η (Cube.push g (v i)) (z (digit g.1 l i))) :
    Same η (Cube.push g (∑ i, w.move h i (v i))) (∑ i, w.move h i (z i)) := by
  intro L ht hp
  rw [map_sum,map_sum,map_sum]
  refine Fintype.sum_equiv (digit g.1 l) _ _ fun i => ?_
  rw [grid_push]
  exact (hv i).place h (w.cut (digit g.1 l i)) L ht hp

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {U H : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {p : Slot.Placement F u} {h : Slot.Room F u η γ} {n : ℕ}
    (P : Calibration.High.Panel h p H U)

omit [CompleteSpace H] in
theorem grid_forward (g : Group3) (ht : Transforms η (P.lift n))
    {x : Sheet Site (Mass F u)}
    (hx : ∀ i, Same η (Cube.push g (x i)) (x (site g.1 i))) (y : Site) :
    Same η (Cube.push g (Bundle.forward w P m n x y))
      (Bundle.forward w P m n x (site g.1 y)) := by
  rw [Bundle.forward,Bundle.children,Bundle.children]
  refine paired_grid h w g
    (v := fun i : Grid m => P.lift n (x (width m • y + i.val)))
    (z := fun i : Grid m => P.lift n (x (width m • site g.1 y + i.val))) ?_
  intro i
  have hh := ht g _ _ (hx (width m • y + i.val))
  rw [site_add,Draw.site_nsmul] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
