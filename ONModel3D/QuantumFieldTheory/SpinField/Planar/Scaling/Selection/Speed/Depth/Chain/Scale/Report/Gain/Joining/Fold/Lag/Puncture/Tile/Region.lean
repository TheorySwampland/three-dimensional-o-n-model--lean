module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Tile.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Belt.Domain

/-! Describe the two kinds of continuous regions at the positions of the physical word. The origin is common to every magnetic leg. Each reference region uses both of its axial endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Tile

open Critical Network MeasureTheory Filter Set
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Recovery.Local.Grid (tile point mem_tile)
open Stress.Fixed.Construction.Mesh.Root (embed nearest)
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (scene Ready)
open Contact (Words)
open Survey (Index)
open Real (exp)
open scoped Topology Classical symmDiff

variable {κ : Type} {F : Flow.Frame κ} {b : Book κ} {t : F.Tone} {u : Words t}
    {j : ℕ} {a v R r δ ε σ : ℝ} {x y z : Point 2} {i c : Site}

def origin (t : F.Tone) := Signal.shift F.ratio.val (scene t)

def center (u : Words t) (n : Fin u.toList.length) : Point 2 :=
  Magnetic.Word.Geometry.loc F.ratio.val (scene t) (u.toList.get n)

def scale (b : Book κ) (u : Words t) (n : Fin u.toList.length) :=
  Short.size b.unit F.ratio.val (scene t) (u.toList.get n)

def axis (r : ℝ) : Point 2 := Pi.single 0 r

def main (b : Book κ) (u : Words t) (δ R : ℝ) : Set (Point 2) :=
  {x | ‖x-origin t‖ ≤ R ∧ ∀ n, scale b u n * δ < ‖x-center u n‖}

def side (r δ R : ℝ) : Set (Point 2) :=
  {x | ‖x‖ ≤ R ∧ r*δ < ‖x‖ ∧ r*δ < ‖x-axis r‖}

theorem measurable_main (b : Book κ) (u : Words t) (δ R : ℝ) : MeasurableSet (main b u δ R) := by
  have h : main b u δ R = Metric.closedBall (origin t) R ∩
      ⋂ n, (Metric.closedBall (center u n) (scale b u n * δ))ᶜ := by
    ext x
    simp only [main,mem_ofPred_eq,mem_inter_iff,mem_iInter,mem_compl_iff,
      Metric.mem_closedBall,dist_eq_norm,not_le]
  rw [h]
  exact measurableSet_closedBall.inter (MeasurableSet.iInter fun _ => measurableSet_closedBall.compl)

theorem measurable_side (r δ R : ℝ) : MeasurableSet (side r δ R) := by
  have h : side r δ R = Metric.closedBall 0 R ∩
      ((Metric.closedBall 0 (r*δ))ᶜ ∩ (Metric.closedBall (axis r) (r*δ))ᶜ) := by
    ext x
    simp only [side,mem_ofPred_eq,mem_inter_iff,mem_compl_iff,
      Metric.mem_closedBall,dist_eq_norm,sub_zero,not_le]
  rw [h]
  exact measurableSet_closedBall.inter
    (measurableSet_closedBall.compl.inter measurableSet_closedBall.compl)

def lost (b : Book κ) (j : ℕ) (u : Words t) (δ R : ℝ) :=
  let p := Contact.marks b t j u
  let a := (Signal.step F j).val
  let L := F.period^j * R
  (tiles a (origin t) (Belt.main p δ L) ∆ main b u δ R) ∪
    ⋃ i : Index p, tiles a 0 (Belt.side (p.get i).2.1 δ L) ∆
      side (scale b u (Target.numbering b j u i)) δ R

theorem measurable_lost (b : Book κ) (j : ℕ) (u : Words t) (δ R : ℝ) :
    MeasurableSet (lost b j u δ R) :=
  ((measurable_tiles ..).symmDiff (measurable_main ..)).union
    (MeasurableSet.iUnion fun _ => (measurable_tiles ..).symmDiff (measurable_side ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Tile
end
