module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Widen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Push

/-! At the same price a change of support is an embedding commuting with the internal projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full

open Network Network.Flow Finset
open Slot (Mass point)
open Initial (Tested)
open Initial.Place (blank)
open Mark.Orbit (push)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry (Group3 Signed)
open scoped Classical

variable {κ A : Type} {F : Network.Flow.Frame κ} {q u : ℝ}
    (h : q ≤ u) (η : Wide)

theorem widen_reindex :
    widen (F := F) h η = N.reindex (includeLocal h) (include_measurable h) := by
  refine ContinuousLinearMap.ext fun w => N.ext fun t => ?_
  rw [widen,reprice,N.eval_push,N.eval_reindex]
  refine congrArg (N.eval _ w) (Table.ext fun x => ?_)
  rw [N.pull_apply,N.pre_apply,ratio,div_self (Slot.price_pos _ _ _).ne',one_mul]

def retract (q : ℝ) (w : Slot.Local F u) : Slot.Local F q :=
  ⟨if Slot.ValidLocal F q w.val then w.val else Placement.empty,
    by split
       · assumption
       exact Placement.valid_empty F q⟩

theorem measurable_retract (q : ℝ) : Measurable (retract (F := F) (u := u) q) := by
  have hs : MeasurableSet {w : Slot.Local F u | Slot.ValidLocal F q w.val} :=
    measurable_subtypeVal (Slot.measurableSet_validLocal F q)
  exact (measurable_subtypeVal.ite hs measurable_const).subtype_mk

theorem widen_injective : Function.Injective (widen (F := F) h η) := by
  let f := N.reindex (retract (F := F) (u := u) q) (measurable_retract q)
  have he : retract q ∘ includeLocal (F := F) h = id := by
    funext x
    exact Subtype.ext (ite_eq_left x.property)
  refine Function.LeftInverse.injective (g := f) fun x => ?_
  rw [widen_reindex]
  unfold f
  refine N.ext fun t => ?_
  rw [N.eval_reindex,N.eval_reindex]
  refine congrArg (N.eval _ x) (Table.ext fun z => ?_)
  rw [N.pre_apply,N.pre_apply]
  exact congrArg t (congrFun he z)

theorem widen_push (g : Signed (Fin 2)) (Y : Mass F q) :
    widen h η (push g Y) = push g (widen h η Y) := by
  rw [widen_reindex]
  refine N.ext fun t => ?_
  rw [N.eval_reindex,Mark.Orbit.eval_push,Mark.Orbit.eval_push,N.eval_reindex]
  refine congrArg (N.eval _ Y) (Table.ext fun x => ?_)
  simp only [Mark.Orbit.pull_at,N.pre_apply]
  rfl


variable [Fintype A]

def liftLetters : (A → Mass F q) →L[ℝ] A → Mass F u :=
  ContinuousLinearMap.pi fun c => (widen h η).comp (ContinuousLinearMap.proj c)

omit [Fintype A] in
theorem lift_apply (Y : A → Mass F q) (c : A) : liftLetters h η Y c = widen h η (Y c) := rfl

omit [Fintype A] in
theorem widen_projection (ρ : Group3 →* Equiv.Perm A) (Y : A → Mass F q) :
    liftLetters h η (Initial.Orbit.project ρ Y) = Initial.Orbit.project ρ (liftLetters h η Y) := by
  funext c
  simp only [lift_apply,Initial.Orbit.project_apply,Pi.smul_apply,Finset.sum_apply,
    Initial.Orbit.action_apply,map_smul,map_sum,widen_push]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full
end
