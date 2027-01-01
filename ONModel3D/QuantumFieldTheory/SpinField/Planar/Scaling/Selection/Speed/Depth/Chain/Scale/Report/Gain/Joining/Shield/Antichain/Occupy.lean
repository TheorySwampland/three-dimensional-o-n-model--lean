module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Full
import Mathlib.Tactic.Ring

/-! Integrate the initial words with their local prices before
applying any later channel. Each price stays attached to its own
word at the first occupied cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory Reference
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

namespace Physical.TreeLaw

attribute [local instance 2000] indexDecidable stopDecidable

variable {B Ω : Type} {m : ℕ} {L : Experiment.Layout m}
    {A : Finset L.Index}

variable [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]

open Precision (marked)
open Precision.Chart (inputs)

def occupy (p : ↥L.leaf → Law (Word B m)) (W : ↥L.leaf → Word B m → ℝ)
    (H : Word B m → Law B) (K : Rules B m) (z : ↥L.nodes → B) :=
  (∏ i, marked p W (fun _ => H) i (cohort z i)) * ∏ i, laterWeight K z i

omit [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem matrix (p : ↥L.leaf → Law (Word B m)) (W : ↥L.leaf → Word B m → ℝ)
    (H : Word B m → Law B) (x : ↥L.leaf → B) :
    (∏ i, marked p W (fun _ => H) i (x i)) =
      ∑ w : ↥L.leaf → Word B m,
        (Law.array p).mass w * (∏ i, W i (w i)) * (Law.array fun i => H (w i)).mass x := by
  refine (Fintype.prod_sum (fun i a => (p i).mass a * W i a * (H a).mass (x i))).trans ?_
  exact sum_congr rfl fun w _ => by simp only [Law.array,prod_mul_distrib]

omit [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem occupied (p : ↥L.leaf → Law (Word B m)) (W : ↥L.leaf → Word B m → ℝ)
    (H : Word B m → Law B) (K : Rules B m) (f : (↥L.nodes → B) → ℝ) :
    value (L := L) (Law.array p).mass (fun i => topRule H K i.val)
      (fun y => (∏ z, W z (root y z)) * f (fun i => y (.inr i))) =
      ∑ z, occupy p W H K z * f z := by
  rw [value,← Equiv.sum_comp (unpack L B),Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [occupy,matrix,sum_mul,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  change (Law.array p).mass x * term _ (pack x z) * ((∏ i, W i (x i)) * f z) = _
  rw [split_term]
  ring

variable [MeasurableSpace Ω]

def response (μ : ProbabilityMeasure Ω) (P : Sensor Ω (Word B m))
    (W : ↥L.leaf → Word B m → ℝ) (H : Word B m → Law B)
    (K : Rules B m) (f : (↥L.nodes → B) → ℝ) :=
  ∫ ω, ∑ z, occupy (inputs P L.leaf ω) W H K z * f z ∂μ.toMeasure

theorem unroll (μ : ProbabilityMeasure Ω) (P : Sensor Ω (Word B m))
    (W : ↥L.leaf → Word B m → ℝ) (H : Word B m → Law B)
    (K : Rules B m) (f : (↥L.nodes → B) → ℝ) :
    value (L := L) (entries (P.draw μ) L.leaf) (fun i => topRule H K i.val)
      (fun y => (∏ z, W z (root y z)) * f (fun i => y (.inr i))) =
      response μ P W H K f := by
  rw [sensor_value]
  exact integral_congr_ae (.of_forall fun ω => occupied (inputs P L.leaf ω) W H K f)

end Physical.TreeLaw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
