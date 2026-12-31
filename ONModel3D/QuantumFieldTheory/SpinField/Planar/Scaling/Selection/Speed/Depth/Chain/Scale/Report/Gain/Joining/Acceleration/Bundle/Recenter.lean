module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Shift

/-! The coordinates of a singleton support are always
relative to its own centre. This is a price-preserving
identification on the whole normal measure space. -/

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

open Letter.Period.Magnetic.Placement (translate center_shift last_shift first_shift hole_shift
  measurable_translate translate_price)

def recenter (x : Site) (w : Fiber F u r {x}) : Local F u := by
  let z := -(r • embed x)
  refine ⟨Letter.Period.Magnetic.Placement.translate z w.val,?_,?_,?_⟩
  · intro i j hij
    change Free F.protect F.ratio.val (Letter.Period.Magnetic.Placement.shift z (w.val.2 i))
      (Letter.Period.Magnetic.Placement.shift z (w.val.2 j))
    simpa only [Free,Apart,Flow.Within,center_shift,last_shift,hole_shift,add_sub_add_right_eq_sub]
      using w.property.1 hij
  · intro i
    change F.period ^ F.octave (Letter.Period.Magnetic.Placement.shift z (w.val.2 i)).first =
      (Letter.Period.Magnetic.Placement.shift z (w.val.2 i)).first
    rw [first_shift]
    exact w.property.2.1 i
  intro i
  obtain ⟨y,hy,hh⟩ := w.property.2.2 i
  obtain rfl := Finset.mem_singleton.mp hy
  change ‖(Letter.Period.Magnetic.Placement.shift z (w.val.2 i)).center‖ +
    F.protect * (Letter.Period.Magnetic.Placement.shift z (w.val.2 i)).last F.ratio.val < u
  rw [center_shift,last_shift]
  exact hh

theorem measurable_recenter (x : Site) :
    Measurable (recenter (F := F) (u := u) (r := r) x) :=
  ((measurable_translate _).comp measurable_subtypeVal).subtype_mk

def home (x : Site) : Space F u r {x} →L[ℝ] Mass F u :=
  N.reindex (recenter x) (measurable_recenter x)

theorem home_norm (x : Site) : ‖home (F := F) (u := u) (r := r) x‖ ≤ 1 :=
  N.norm_reindex_le _ _

theorem home_point (x : Site) (w : Fiber F u r {x}) :
    home x (Support.point η w) = Slot.point η (recenter x w) := by
  rw [home,Support.point,map_smul,N.reindex_dirac,Slot.point]
  exact congrArg (fun c : ℝ => c • N.dirac (recenter x w)) (translate_price _ _ _ _).symm

theorem shift_cancel (z : QFTInfra.Foundation.Point 2) (w : Flow.Family) :
    Letter.Period.Magnetic.Placement.translate (-z)
      (Letter.Period.Magnetic.Placement.translate z w) = w := by
  change (⟨w.1,_⟩ : Flow.Family) = _
  refine congrArg (fun f => (⟨w.1,f⟩ : Flow.Family)) ?_
  funext i
  change Letter.Period.Magnetic.Placement.shift (-z)
    (Letter.Period.Magnetic.Placement.shift z (w.2 i)) = w.2 i
  cases w.2 i <;> simp [Letter.Period.Magnetic.Placement.shift]

theorem home_move (x : Site) (μ : Space F u r {0}) :
    home x (Start.move F u r x μ) = Support.toSlot r μ := by
  apply N.ext
  intro f
  rw [home,Start.move,Support.toSlot,N.eval_reindex,N.eval_reindex,N.eval_reindex]
  refine congrArg (N.eval _ μ) (Network.Table.ext fun w => ?_)
  rw [N.pre_apply,N.pre_apply,N.pre_apply]
  exact congrArg f (Subtype.ext (shift_cancel _ w.val))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle
end
