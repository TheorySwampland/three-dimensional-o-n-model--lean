module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Family

/-! The graph measure carries a contraction with the inverse
geometric motion, matching the pullback on letter vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube

open Network Network.Flow
open Recovery.Letter.Restart.Symmetry (Group3 point_linear)
open Letter.Period.Magnetic (N)
open Mark.Orbit (polarity measurable_polarity abs_polarity)
open Slot (Mass Local point)

variable {κ : Type} {F : Frame κ} {u : ℝ} (g h : Group3)

theorem measurable_turn : Measurable (turn (F := F) (u := u) g) := by
  have hc : Measurable (item g) := by
    refine Measurable.sumElim (measurable_inl.comp ?_) (measurable_inr.comp ?_)
    · exact ((point_linear g.1).continuous.measurable.comp measurable_fst).prodMk
        ((measurable_fst.comp measurable_snd).prodMk
          ((measurable_of_countable g.2.perm).comp (measurable_snd.comp measurable_snd)))
    exact ((point_linear g.1).continuous.measurable.comp measurable_fst).prodMk measurable_snd
  have hp : Measurable (family g) :=
    measurable_family fun n => (measurable_mk n).comp (measurable_pi_iff.mpr
      fun i => hc.comp (measurable_pi_apply i))
  exact (hp.comp measurable_subtypeVal).subtype_mk

def push : Mass F u →L[ℝ] Mass F u :=
  N.push (turn g) (polarity g.2 ∘ Subtype.val) (measurable_turn g)
    ((measurable_polarity g.2).comp measurable_subtypeVal) zero_le_one
    (fun _ => (abs_polarity g.2 _).le)

def pull : Table.Map (Local F u) →L[ℝ] Table.Map (Local F u) :=
  N.pull (turn g) (polarity g.2 ∘ Subtype.val) (measurable_turn g)
    ((measurable_polarity g.2).comp measurable_subtypeVal) zero_le_one
    (fun _ => (abs_polarity g.2 _).le)

theorem push_norm : ‖push (F := F) (u := u) g‖ ≤ 1 := N.norm_push_le _ _ _ _ _ _

theorem pull_at (f : Table.Map (Local F u)) (w : Local F u) :
    pull g f w = polarity g.2 w.val * f (turn g w) := rfl

theorem eval_push (μ : Mass F u) (f : Table.Map (Local F u)) :
    N.eval _ (push g μ) f = N.eval _ μ (pull g f) := rfl

theorem push_mul (μ : Mass F u) : push g (push h μ) = push (g*h) μ := by
  apply N.ext
  intro f
  rw [eval_push,eval_push,eval_push]
  refine congrArg (N.eval _ μ) (Table.ext fun w => ?_)
  rw [pull_at,pull_at,pull_at,turn_mul,polarity_mul,mul_assoc]
  rfl

theorem push_point (η : Wide) (w : Local F u) :
    push g (point η w) = polarity g.2 w.val • point η (turn g w) := by
  rw [point,map_smul,push,N.push_dirac,point,price_turn,smul_comm]
  rfl

def action : Mass F u →L[ℝ] Mass F u := push g⁻¹

theorem action_norm : ‖action (F := F) (u := u) g‖ ≤ 1 := push_norm _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube
end
