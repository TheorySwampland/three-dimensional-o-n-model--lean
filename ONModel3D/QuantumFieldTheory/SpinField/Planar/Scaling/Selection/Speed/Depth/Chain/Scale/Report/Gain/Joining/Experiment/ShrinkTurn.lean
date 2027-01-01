module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Push
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Delay

/-! A signed rotation commutes with ordinary contraction, including the marks of the uncompressed local graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical Reference
open Selection.Network Selection.Network.Flow
open Selection.Network.Flow.Slot (Local Mass Room point scale)
open Selection.Letter.Period.Magnetic
open Selection.Letter.Period.Magnetic.Initial.Place (Invariant)
open Selection.Letter.Period.Magnetic.Initial.Window (shrink shrink_tested shrink_point reduced)
open Recovery.Letter.Restart.Symmetry (Group3)
open Calibration.Symmetry
open Calibration.Symmetry.Cube (push push_point turn item probe Same Cover)
open Selection.Network.Flow.Mark.Orbit (polarity)
open scoped Classical

namespace Price

variable {κ : Type} {F : Frame κ} {u γ : ℝ} {η θ : Wide} {o : F.Tables}
    (h : Room F u η γ) (n : ℕ) (g : Group3)

theorem push_shrink (x : Mass F u) :
    push g (shrink h n x) = shrink h n (push g x) := by
  apply N.ext
  intro f
  have ha : Initial.Tested (fun z => N.eval _ (push g (shrink h n z)) f) :=
    shrink_tested h n (Cube.pull g f)
  have hb : Initial.Tested (fun z => N.eval _ (shrink h n (push g z)) f) :=
    Cube.tested_push g (shrink_tested h n f)
  refine congrFun (ha.ext_point η hb fun w => ?_) x
  have ht : turn g (reduced h n w) = reduced h n (turn g w) := by
    apply Subtype.ext
    refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
    change item g (Item.scale (scale F n) (w.val.2 i)) =
      Item.scale (scale F n) (item g (w.val.2 i))
    cases w.val.2 i <;> simp only [item,Item.scale,Sum.map_inl,Sum.map_inr,map_smul]
  have hs : polarity g.2 (reduced h n w).val = polarity g.2 w.val := by
    refine Finset.prod_congr rfl fun i _ => ?_
    let a (x : Item) := if x.marks = 0 then g.2.sign x.pin.2.2 else 1
    change a (Item.scale _ (w.val.2 i)) = a (w.val.2 i)
    cases w.val.2 i <;> rfl
  rw [shrink_point,push_point,push_point,ht,hs,map_smul (shrink h n),shrink_point]

end Price
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
