module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Route.Stage

/-! A leg update only needs the size of the input graph. Its bound holds with any smaller budget for sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation.Route.Trace

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber)
open Precision.Seed (Bare Mark)

variable {κ I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z]
    {F : Frame κ} {u r B C K : ℝ} {X Y : Finset Site} {η θ a d : Wide}
open Acceleration.Start.Local (Row budget budget_nonneg region site)
open Acceleration.Start.Contact (PointRow length_le)
open Acceleration.Start.Transfer
open scoped NNReal

def Cuts (Y : Finset Site) (R : Row F u r X B) : Prop :=
  ∀ w, ‖R.run w‖ ≤ budget F Y w.val * B

theorem Cuts.point (Y : Finset Site) (P : PointRow F u r X B) : Cuts Y P.row := by
  intro w
  refine (norm_sum_le (range w.val.1) (fun i => P.step i w)).trans ((sum_le_sum (g := fun _ => B) fun i _ => ?_).trans ?_)
  · unfold PointRow.step
    split
    · exact P.bound i w ‹_›
    rw [norm_zero]
    exact P.nonneg
  rw [sum_const,card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (length_le ..) P.nonneg

theorem Cuts.enlarge {P : Row F u r X B} {h : B ≤ C} (hp : Cuts Y P) :
    Cuts Y (P.enlarge h) :=
  fun w => (hp w).trans (mul_le_mul_of_nonneg_left h (budget_nonneg ..))

theorem Cuts.discount {P : Row F u r X B} {h : 1 ≤ C} (hp : Cuts Y P) :
    Cuts Y (P.discount h) :=
  fun w => ((Row.reduce h (Row.depth w)).le_of_opNorm_le_of_le
    (Row.reduce_norm h _) (hp w)).trans_eq (one_mul _)

theorem Cuts.sum {ι : Type} [Countable ι] {c : ι → ℝ} {P : ∀ i, Row F u r X (c i)}
    {h : HasSum c C} (hp : ∀ i, Cuts Y (P i)) : Cuts Y (Row.sum P h) :=
  fun w => tsum_of_norm_bounded (h.mul_left (budget F Y w.val)) fun i => hp i w

theorem Cuts.total {ι : Type} [Fintype ι] {c : ι → ℝ} {P : ∀ i, Row F u r X (c i)}
    (hp : ∀ i, Cuts Y (P i)) : Cuts Y (Row.total P) :=
  Cuts.sum (h := hasSum_fintype c) hp

def Small (Y : Finset Site) (D : Bare F u r X η θ B) :=
  ∀ a j w, ‖D.run a j w‖ ≤ budget F Y w.val * B^(j+1)

theorem Small.add {D : Bare F u r X η θ B} {E : Bare F u r X η θ C}
    (hd : Small Y D) (he : Small Y E) : Small Y (D.add E) := by
  intro a j w
  refine (norm_add_le _ _).trans ((add_le_add (hd a j w) (he a j w)).trans ?_)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    (pow_add_pow_le (zero_le_one.trans D.one) (zero_le_one.trans E.one) (Nat.succ_ne_zero _))
    (budget_nonneg ..)

end Activation.Route.Trace

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
