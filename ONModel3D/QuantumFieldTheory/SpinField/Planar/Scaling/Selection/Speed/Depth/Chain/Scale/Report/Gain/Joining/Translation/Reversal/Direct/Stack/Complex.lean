module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Projection
import Mathlib.Tactic.Positivity

/-! Evaluate the same packet on complex activities and a complex physical table. -/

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

open Acceleration.Bundle (Activity)
open Shield.Final.Frozen (line)

def measured : ContinuousMultilinearMap ℝ (fun i => Space F u r (site h i))
    (Hull Tape →L[ℂ] ℂ) :=
  (sampling g η (support T)).compContinuousMultilinearMap
    ((layout g h).product η g.protect g.small)

def operator : ContinuousMultilinearMap ℂ (fun i => Hull (Space F u r (site h i)))
    (Hull Tape →L[ℂ] ℂ) :=
  (complexify (measured g η h)).choose

theorem operator_bound :
    ‖operator g η h‖ ≤ 2^T.card * (exp (η.val * Arc.overhead F r (support T)) * exp η.val) := by
  refine (complexify (measured g η h)).choose_spec.1.trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
  exact mul_le_mul (sampling_bound g η _) (((layout g h).norm_product_le η g.protect g.small).trans_eq
    (cost g η h)) (norm_nonneg _) (Real.exp_pos _).le

def output (q : ℝ) (y : Hull (Activity F u r)) (v : Hull Tape) :=
  operator g η h (fun i => slot F u r (q^2) (site h i) y) v

theorem output_real (q : ℝ) (y : Activity F u r) (v : Tape) :
    output g η h q (embed _ y) (embed Tape v) = ↑(read g η h v (line q y)) := by
  simp only [output,slot_real]
  let x := fun i => Bundle.view F u r (q^2) (site h i) y
  rw [operator,(complexify (measured g η h)).choose_spec.2 x]
  exact sampling_apply g η ((layout g h).product η g.protect g.small x) v

theorem output_regular (q : ℝ) {y : ℂ → Hull (Activity F u r)} {v : ℂ → Hull Tape} {t : ℂ}
    (hy : AnalyticAt ℂ y t) (hv : AnalyticAt ℂ v t) :
    AnalyticAt ℂ (fun z => output g η h q (y z) (v z)) t := by
  have hh i : AnalyticAt ℂ (fun z => slot F u r (q^2) (site h i) (y z)) t :=
    slot_regular hy
  have hm := (operator g η h).analyticAt.comp (analyticAt_pi_iff.mpr hh)
  exact ((ContinuousLinearMap.id ℂ (Hull Tape →L[ℂ] ℂ)).analyticAt_bilinear _).comp
    (hm.prod hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack
end
