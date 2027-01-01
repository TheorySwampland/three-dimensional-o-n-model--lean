module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Canonical.Transfer

/-! The canonical representative identifies all equal unordered
readings, and signed spatial transport commutes with it exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Canonical

open Network Network.Flow Finset
open Slot (Local Mass point)
open Letter.Period.Magnetic (N)
open Recovery.Letter.Restart.Symmetry (Group3)
open Turn (Same)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u : ℝ} {η : Wide}

theorem permute (η : Wide) (w : Local F u) (e : Order w) :
    fix (point η (reorder w e)) = fix (point η w) := by
  rw [points,points]
  refine congrArg ((Fintype.card (Order w):ℝ)⁻¹ • ·)
    (Fintype.sum_equiv (Equiv.mulLeft e) _ _ fun _ => rfl)

theorem identical (hA : 1 ≤ F.protect) {x y : Mass F u} (he : Same η x y) :
    fix x = fix y := by
  apply N.ext
  intro t
  refine he (((N.eval (Local F u)).flip t).comp fix) ⟨pull t,fun _ => rfl⟩ ?_
  intro w b hb
  obtain ⟨e,rfl⟩ := equivalent w hA b hb
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,permute]

theorem push (η : Wide) (hA : 1 ≤ F.protect) (g : Group3) (x : Mass F u) :
    fix (Cube.push g x) = Cube.push g (fix x) := by
  apply N.ext
  intro t
  let f := (N.eval (Local F u)).flip t
  have hf : Letter.Period.Magnetic.Initial.Tested f := ⟨t,fun _ => rfl⟩
  refine congrFun ((Cube.tested_push g (tested hf)).ext_point η
    (tested (Cube.tested_push g hf)) ?_) x
  intro w
  change f (fix (Cube.push g (point η w))) = f (Cube.push g (fix (point η w)))
  refine congrArg f ?_
  rw [Cube.push_point,map_smul,points,points,map_smul,map_sum]
  rw [smul_comm]
  refine congrArg ((Fintype.card (Order w):ℝ)⁻¹ • ·) ?_
  rw [Finset.smul_sum]
  exact sum_congr rfl fun e _ => by
    rw [Cube.push_point,Turn.nodes_sign g hA,Turn.nodes_sign g hA,reorder_nodes w (e : Order w)]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Canonical
end
