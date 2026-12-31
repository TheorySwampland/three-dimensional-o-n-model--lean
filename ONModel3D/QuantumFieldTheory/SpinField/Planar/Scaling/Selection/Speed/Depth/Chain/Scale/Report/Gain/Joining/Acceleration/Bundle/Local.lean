module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Recenter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Single

/-! Neither dropping the extra weight nor extending the
declared support changes the singleton coordinate recovered
from a microscopic activation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle

open Filter
open scoped Topology


open scoped Classical ENNReal
open Network Network.Flow
open Network.Flow.Slot (Mass Local)
open Letter.Period.Magnetic (N)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Carrier)
variable {κ : Type} {F : Frame κ} {u v r A : ℝ} {η θ : Wide} {X : Finset Site}

open Letter.Period.Magnetic.Placement (translate_price center_shift first_shift marks_shift)

theorem move_include (hv : v ≤ u) (x : Site) (μ : Space F v r {0}) :
    Start.includeCell F r hv (Finset.Subset.refl {x}) (Start.move F v r x μ) =
      Start.move F u r x (Start.includeCell F r hv (Finset.Subset.refl {0}) μ) := by
  apply N.ext
  intro f
  simp only [Start.move,Start.includeCell,N.eval_reindex]
  exact congrArg (N.eval _ μ) (Network.Table.ext fun w => by
    simp only [N.pre_apply]
    rfl)

theorem move_drop (hη : η.val ≤ θ.val) (x : Site) (μ : Space F u r {0}) :
    Start.drop F u r {x} hη (Start.move F u r x μ) =
      Start.move F u r x (Start.drop F u r {0} hη μ) := by
  apply N.ext
  intro f
  rw [Start.move,Start.drop,Start.drop,N.eval_push,N.eval_reindex,
    N.eval_reindex,N.eval_push]
  refine congrArg (N.eval _ μ) (Network.Table.ext fun w => ?_)
  rw [N.pre_apply,N.pull_apply,N.pull_apply,N.pre_apply]
  have hd : Start.damp F (θ.val-η.val) (Start.relocate x w).val =
      Start.damp F (θ.val-η.val) w.val := by
    change Start.damp F _ (Letter.Period.Magnetic.Placement.translate (r • embed x) w.val) = _
    simp only [Start.damp,Slot.size,Letter.Period.Magnetic.Placement.translate,count,gaps,
      Function.comp_apply,marks_shift,first_shift,center_shift,Volume.omega_translate]
    rfl
  rw [hd]
  rfl

theorem seed {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (S : Start.Source F u r θ V) (hη : η.val ≤ θ.val) (x : Site) (y : V) :
    home x (Start.drop F u r {x} hη (Start.select F u r {x} (S.seed {x} 1 (fun _ => y)))) =
      Support.toSlot r (Start.includeCell F r S.lower (Finset.Subset.refl {0})
        (Start.drop F (r/2) r {0} hη (S.column x y))) := by
  rw [S.seed_singleton,Start.Source.place,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,Start.drop_include,move_drop,move_include,home_move]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle
end
