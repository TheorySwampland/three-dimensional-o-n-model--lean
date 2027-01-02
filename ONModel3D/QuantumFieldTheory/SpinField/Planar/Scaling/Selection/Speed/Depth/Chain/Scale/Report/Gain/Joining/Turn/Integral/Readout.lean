module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Sphere.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Row.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Weight

/-! Convert the shell identities to the signed source vector and to the invariant tail contracted with the right endpoint coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral

open Finset Network Network.Flow
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Network.Flow.Frame (unit)
open Calibration.Symmetry
open Calibration.Parent.Seed
open Critical
open Recovery.Letter.Restart.Symmetry (Group3)
open Network.Eliminate (low)
open Mark.Group.Band (Covariant)
open Experiment.Price (rotate)
open Scaling.Selection.Letter.Period.Magnetic.Initial
open scoped Classical
variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {Q : FieldLaw 2} {Δ P : ℝ}
    {sp : Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {F : Frame κ} {T : Tuning κ} {V W : Flow.Family → ℝ} {o : F.Tables} {d : ℕ}
    (s : F.Solvable ι T d o V)
    (hp : Slot.Placement F (1/3)) (hf : Fit F)
    (hq : F.Paid T F.bound) (ha : Room.Ample F T F.bound)
    (hi : Place.Invariant F W) (ht : Cube.Preserves F W)

variable (E : F.Quantity o (Frame.Place d)) (hE : E.weight = F.placed d)
    (h : Sphere.Respects T E W)

set_option maxHeartbeats 900000
include hp hf ha h

include hq in
theorem source_of (hX : Covariant sp e (Kernel.rear F))
    (G : F.Quantity o ℕ) (hG : G.weight = Weight.one) (g : Group3) (c : Fin 2) (l : Fin d) :
    rotate sp e g (fun a => (F.source T E hE G hG).form W (a,c,l)) =
      g.2.sign c • (fun a => (F.source T E hE G hG).form W (a,g.2.perm c,l)) := by
  simp only [Tally.source_form E hE G hG hq]
  exact Row.colour (w := fun i => F.topWord i unit.2) (u := F.ends.left)
    (fun i => F.topWord_plain i unit.2) hX
    (fun k i j he => Rigid.signs_eq k hf ((hf.outer i).legal _) ((hf.outer j).legal _) he)
    (fun i b => (F.halo T E hE G hG).form W (F.sample T i b,l))
    (fun k i j he c => Sphere.halo hp hf ha hE h G hG he c l) g c

omit [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem tail_of (hX : Covariant sp e (Mark.column F ℝ)) (g : Group3) (l : Fin d) :
    rotate sp e g (fun a => ∑ i, F.ends.right a i * (F.tail T E hE).form W (i,l)) =
      fun a => ∑ i, F.ends.right a i * (F.tail T E hE).form W (i,l) := by
  exact Row.scalar (w := F.lowWord) (u := F.ends.right) F.lowWord_plain hX
    (fun k i j he => Rigid.signs_eq k hf ((hf.inner i).legal _) ((hf.inner j).legal _) he)
    (fun i => (F.tail T E hE).form W (i,l))
    (fun k i j he => Sphere.exterior hp hf ha hE h he l) g

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral
end
