module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Turn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Move the reversal through restriction and every normal arm operation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity

open Network Network.Flow
open Mark (negative)
open Mark.Orbit (polarity)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open scoped Classical

open Critical (Spacing)
open Registration
open Registration.Arm (Anchor)

variable {κ I : Type} {F : Frame κ} {M : Model F}
    {K τ H r : ℝ} {u : I → Atlas.Space} {x : I} {t ρ : Spacing}

def restricted (M : Model F) (u : I → Atlas.Space) (r : ℝ) (x : I) :
    M.support u r {x} →L[ℝ] M.support u r {x} :=
  N.push id (fun y => polarity negative y.val.word) measurable_id
    ((Mark.Orbit.measurable_polarity negative).comp (Graph.measurable_word.comp measurable_subtypeVal))
    zero_le_one (fun y => (Mark.Orbit.abs_polarity negative y.val.word).le)

theorem restrict_neg (y : N Graph) :
    M.restrict u r {x} (neg y) = restricted M u r x (M.restrict u r {x} y) := by
  apply N.ext
  intro f
  rw [Model.restrict,neg,restricted,N.eval_push,N.eval_push,N.eval_push,N.eval_push]
  refine congrArg (N.eval _ y) (Table.ext fun g => ?_)
  simp only [N.pull_apply,id_eq,Function.comp_apply]
  by_cases h : M.Valid u r {x} g
  · rw [Model.pick,dite_eq_left h,mul_left_comm]
  rw [Set.indicator_of_notMem (show g ∉ {g | M.Valid u r {x} g} from h),zero_mul,
    zero_mul,mul_zero]

theorem apply_neg {n : ℕ} {s : ℝ} {a : Spacing} (c : Arm.Conditions M τ)
    (h : Arm.Step M (u x) (u x) r s a n) (y : N Graph) :
    Arm.applyTo (u := u) (q := u) (x := x) (y := x) c h (neg y) =
      restricted M u s x (Arm.applyTo (u := u) (q := u) (x := x) (y := x) c h y) := by
  rw [Arm.applyTo,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,restrict_neg]
  apply N.ext
  intro f
  simp only [Arm.advance,restricted,N.eval_push]
  refine congrArg (N.eval _ (M.restrict u r {x} y)) (Table.ext fun g => ?_)
  simp only [N.pull_apply,id_eq,Arm.target,Unroll.sign_grow]
  rw [mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity
end
