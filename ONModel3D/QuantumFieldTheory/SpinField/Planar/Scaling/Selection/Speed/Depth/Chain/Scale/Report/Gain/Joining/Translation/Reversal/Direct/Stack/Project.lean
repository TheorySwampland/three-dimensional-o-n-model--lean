module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Test

/-! Evaluate a normal graph on the moving scalar table. Extension in the table argument has norm at most one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack

open Finset Filter Metric Network Network.Flow Acceleration
open Acceleration.Support (Fiber Space)
open Acceleration.Register (Packet support subset_support)
open Acceleration.Cluster (Scheme site)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Placement (stack)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u r H δ : ℝ} {a m : ℕ}
    {X : Finset Site} {T : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (η : Wide) (h : Packet H T)

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000

open Acceleration.Scalar (Hull embed test test_norm test_embed)
open Shield.Frontier.Letter.Activation.Record
open Real (exp)

abbrev Tape := Table.Map Flow.Family

def dual : (Tape →L[ℝ] ℝ) →L[ℝ] Hull Tape →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := test
      map_add' := fun x y => ContinuousLinearMap.ext fun w => map_add w.val x y
      map_smul' := fun a x => ContinuousLinearMap.ext fun w => map_smul w.val a x }
    1 fun x => by rw [one_mul]; exact test_norm x

def project (X : Finset Site) : Tape →L[ℝ] Table.Map (Fiber F u r X) :=
  Arc.change g.protect (g.small.le.trans (by norm_num)) r X η η

theorem project_bound (X : Finset Site) :
    ‖project g η X‖ ≤ exp (η.val * Arc.overhead F r X) :=
  N.norm_pull_le _ _ _ _ _ _

def sampling (X : Finset Site) :
    Space F u r X →L[ℝ] Hull Tape →L[ℂ] ℂ :=
  dual.comp ((((ContinuousLinearMap.compL ℝ Tape (Table.Map (Fiber F u r X)) ℝ).flip
    (project g η X))).comp (N.eval _))

theorem sampling_apply (μ : Space F u r X) (v : Tape) :
    sampling g η X μ (embed Tape v) = ↑(N.eval _ μ (project g η X v)) :=
  test_embed ((N.eval _ μ).comp (project g η X)) v

theorem sampling_bound (X : Finset Site) :
    ‖sampling g η X‖ ≤ exp (η.val * Arc.overhead F r X) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun μ => ?_
  change ‖test ((N.eval _ μ).comp (project g η X))‖ ≤ _
  rw [mul_comm]
  exact (test_norm _).trans (((N.eval _ μ).opNorm_comp_le _).trans
    (mul_le_mul_of_nonneg_left (project_bound g η X) (norm_nonneg μ)))

theorem project_point (w : Fiber F u r X) (v : Tape) :
    N.eval _ (Support.point η w) (project g η X v) = F.diagram.level η w.val * v w.val := by
  rw [Support.point,map_smul,_root_.smul_apply,smul_eq_mul,N.eval_dirac]
  exact Arc.change_value g.protect (g.small.le.trans (by norm_num)) le_rfl _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack
end
