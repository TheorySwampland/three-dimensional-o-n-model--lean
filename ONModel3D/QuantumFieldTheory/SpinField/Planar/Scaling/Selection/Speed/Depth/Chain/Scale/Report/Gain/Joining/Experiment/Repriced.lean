module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.LocalPrice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Push

/-! The actual normal graph and all its turns have identical readings when repriced at the weaker width. -/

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

open Selection.Letter.Period.Magnetic.Recovery (reprice reprice_point reprice_tested)

variable (q : Room F u θ γ) (hw : η.val ≤ θ.val)

theorem pushed_reprice (x : Mass F u) :
    push g (reprice (le_refl u) hw x) = reprice (le_refl u) hw (push g x) := by
  apply N.ext
  intro f
  have ha : Initial.Tested (fun z : Mass F u => N.eval _ (push g (reprice (le_refl u) hw z)) f) :=
    reprice_tested (le_refl u) hw (Cube.pull g f)
  have hb : Initial.Tested (fun z : Mass F u => N.eval _ (reprice (le_refl u) hw (push g z)) f) :=
    Cube.tested_push g (reprice_tested (le_refl u) hw f)
  refine congrFun (ha.ext_point θ hb fun w => ?_) x
  rw [reprice_point,push_point,push_point,map_smul (reprice (F := F) (le_refl u) hw),reprice_point]
  rfl

theorem repriced (hs : Flow.value F.cost F.period_pos o η.width =
    Flow.value F.cost F.period_pos o θ.width) (O : Flow.Family) (x : Mass F u) :
    probe h o O (reprice (le_refl u) hw x) = probe q o O x := by
  have ht : Initial.Tested (fun z => probe h o O (reprice (le_refl u) hw z)) :=
    reprice_tested (le_refl u) hw (Slot.readAt h.fit.one h.upper η O o (F.slice o η.width))
  have hv : Initial.Tested (probe q o O) := ⟨_,fun _ => rfl⟩
  refine congrFun (ht.ext_point θ hv fun w => ?_) x
  rw [reprice_point,probe,probe,Slot.pairing_point,Slot.pairing_point,F.put_slice,F.put_slice,hs]
  rfl

end Price
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
