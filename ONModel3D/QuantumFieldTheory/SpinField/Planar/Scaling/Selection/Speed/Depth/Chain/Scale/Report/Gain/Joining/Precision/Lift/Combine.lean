module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift.Push
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-! Each input graph can have a different support and letter type.
Compose the actual multilinear placement with an arbitrary private
decision rule on all the selected letters. The unmarked result is
the original placement of the unmarked inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift

open Finset Activity
open UniqueCFT.Report (Law)
open scoped Classical

variable {ι Y : Type*} [Fintype ι] [DecidableEq ι] [Fintype Y]
    {X E : ι → Type*} [∀ i, Fintype (X i)] [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M : ContinuousMultilinearMap ℝ E F) (d : ∀ i, X i → E i)
    (K : (∀ i, X i) → Law Y)

def placed (M : ContinuousMultilinearMap ℝ E F) (d : ∀ i, X i → E i)
    (x : ∀ i, X i) := M fun i => d i (x i)

def combine (M : ContinuousMultilinearMap ℝ E F) (d : ∀ i, X i → E i)
    (K : (∀ i, X i) → Law Y) := push K (placed M d)

theorem combine_sum : ∑ y, combine M d K y = M (fun i => ∑ x, d i x) := by
  rw [combine,sum_push,M.map_sum d]
  rfl

theorem placed_cost : size (placed M d) ≤ ‖M‖ * ∏ i, size (d i) := by
  unfold size placed
  refine (sum_le_sum (s := univ) fun x _ => M.le_opNorm (fun i => d i (x i))).trans_eq ?_
  rw [← mul_sum,Fintype.prod_sum (fun i x => ‖d i x‖)]

theorem combine_cost : size (combine M d K) ≤ ‖M‖ * ∏ i, size (d i) :=
  (push_cost _ _).trans (placed_cost M d)

theorem combine_change (J : (∀ i, X i) → Law Y) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x, ∑ y, |(K x).mass y - (J x).mass y| ≤ r) :
    size (combine M d K - combine M d J) ≤ r * (‖M‖ * ∏ i, size (d i)) :=
  (change_cost K J _ h).trans (mul_le_mul_of_nonneg_left (placed_cost M d) hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift
end
