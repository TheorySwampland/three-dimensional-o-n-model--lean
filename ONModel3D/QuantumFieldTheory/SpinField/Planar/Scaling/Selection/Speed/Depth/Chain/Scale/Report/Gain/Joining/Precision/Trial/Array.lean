module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Block.Extract
import Mathlib.Tactic.Ring

/-! Distribute each private tilt into the same row as its original
sensor. The identity holds for signed tests without normalizing
the rows, and includes the unused input sites exactly once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision

open Finset

open UniqueCFT.Report (Law)
open Carrier.Balance (Image)
open scoped Classical

variable {I J A B : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype B]
    [DecidableEq I] [DecidableEq J]

theorem restrict_array (p : J → Law A) (e : I ↪ J) :
    Image (Law.array p) (Law.array (p ∘ e)) (fun y => y ∘ e) := by
  intro x
  simpa [Law.mean,Law.array,Law.total,Meet.Prefix.collect,sum_filter] using
    Seed.Extract.mean e p (fun _ _ => 1) x

def marked (p : I → Law A) (W : I → A → ℝ) (K : I → A → Law B) (i : I) (b : B) :=
  ∑ a, (p i).mass a * W i a * (K i a).mass b

omit [Fintype I] [DecidableEq I] in
theorem marked_sum (p : I → Law A) (W : I → A → ℝ) (K : I → A → Law B) (i : I) :
    ∑ b, marked p W K i b = (p i).mean (W i) := by
  unfold marked
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => by rw [← mul_sum,Law.total,mul_one]

theorem weighted_array (p : I → Law A) (W : I → A → ℝ) (K : I → A → Law B)
    (f : (I → B) → ℝ) :
    (Law.array p).mean (fun x => (∏ i, W i (x i)) *
      (Law.array fun i => K i (x i)).mean f) =
      ∑ y, (∏ i, marked p W K i (y i)) * f y := by
  simp only [Law.mean,Law.array,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [show (∏ i, marked p W K i (y i)) = ∑ x : I → A,
      ∏ i, (p i).mass (x i) * W i (x i) * (K i (x i)).mass (y i) from
    Fintype.prod_sum (fun i a => (p i).mass a * W i a * (K i a).mass (y i)),sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_mul_distrib,prod_mul_distrib]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision
end
