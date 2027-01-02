module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Refine

/-! Moving a diagram changes neither its tuning nor any relative protected separation. Light-contact refinement changes no magnetic signs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid

open Finset Network Network.Flow
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 point_linear)
open Calibration.Symmetry
open Scaling.Selection.Letter.Period.Magnetic
open scoped Classical
variable {κ : Type} {F : Frame κ} (R : Rigid) {w v : Flow.Family} {q : Flow.Sphere}
    {n m k : ℕ} {A B : ℝ}
open Room (tag)

theorem free (A B : ℝ) (i j : Item) : Free A B (R.item i) (R.item j) ↔ Free A B i j := by
  simp only [Free,Apart,Within,R.center,R.last,R.hole,R.gap]

theorem legal (hw : Legal A B w.2) : Legal A B (R.family w).2 :=
  fun i j hij => (R.free _ _ (w.2 i) (w.2 j)).mpr (hw hij)

theorem tuned (hw : F.Tuned w) : F.Tuned (R.family w) := by
  intro i
  change F.period ^ F.octave (R.item (w.2 i)).first = (R.item (w.2 i)).first
  rw [R.first]
  exact hw i

theorem proper (hw : Room.Proper F w) : Room.Proper F (R.family w) :=
  ⟨R.legal hw.legal,R.tuned hw.tuned⟩

theorem yield_sign (g : Group3) (F : Frame κ) (m : ℕ) (w : Flow.Family) (q : Flow.Sphere) :
    polarity g.2 (F.yielded m (tag (w,q))).1 = polarity g.2 w := by
  refine prod_congr rfl fun j _ => ?_
  let f (i : Item) := if i.marks = 0 then g.2.sign i.pin.2.2 else 1
  change f (Flow.yield F.protect (F.finer m) q (w.2 j)) = f (w.2 j)
  rw [Flow.yield]
  split
  · cases w.2 j <;> rfl
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
