module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Delay
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Three finite convolutions suffice for the explicit letters, earlier inverse insertions and their Taylor coefficients. The outer volume enters only through the residual bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel

open Finset Filter Network Network.Flow
open Scaling.Selection.Letter.Period.Magnetic (N)
open Precision.Shuffle (splitAt sign)
open Acceleration.Start (width width_lower width_upper)
open scoped Classical Topology

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {X : Finset Site} {B : ℝ}
    {D : Record F W η θ B X} {T U : Reading W} {x : ℕ → N W} {t z : ℝ} {m n : ℕ}
open Acceleration.Start (geometric_count)
variable {C Z P : ℝ} {l k i q : ℕ}
    (hd : D.closed) (hC : 1 ≤ C) (hx : ∀ i, ‖x i‖ ≤ C^(X.card+i))
    (hZ : D.unitCost C ≤ Z) (hP : 0 ≤ P) (hU : ∀ i, ‖U η i‖ ≤ P * Z^i)

theorem split_budget {f : ℕ → ℕ → ℝ} (hP : 0 ≤ P) (hn : n ≤ m)
    (h : ∀ i j, i+j = n → ‖f i j‖ ≤ P) :
    ‖splitAt n f‖ ≤ 2^m * P := by
  refine (norm_sum_le ..).trans ((sum_le_card_nsmul _ _ P (fun i hi => ?_)).trans ?_)
  · exact h i _ (Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi)))
  rw [nsmul_eq_mul,card_range]
  exact mul_le_mul_of_nonneg_right
    ((geometric_count n).trans (pow_le_pow_right₀ one_le_two hn)) hP

include hd hC hx hZ hP hU

theorem collateral (m : ℕ) :
    ‖splitAt m (fun l i => partRead D U x l i / ((i+1:ℕ):ℝ))‖ ≤
      Z^X.card * P * (8*Z)^m := by
  have hz := zero_le_one.trans ((D.unitCost_one hC).trans hZ)
  have hp : 0 ≤ Z^X.card * P * Z^m := by positivity
  have hh : Z^X.card * P * (8*Z)^m =
      2^m * (2^m * (2^m * (Z^X.card * P * Z^m))) := by
    rw [show (8:ℝ) = 2 * (2*2) by norm_num,mul_pow,mul_pow,mul_pow]
    ring
  rw [hh]
  refine split_budget (by positivity) le_rfl fun l j hj => ?_
  rw [norm_div,Real.norm_of_nonneg (Nat.cast_nonneg _)]
  refine (div_le_self (norm_nonneg _) (by simp)).trans ?_
  rw [partRead]
  refine split_budget (by positivity) (show j ≤ m by omega) fun k r hr => ?_
  rw [splitAt,mul_sum]
  refine split_budget (by positivity) (show r ≤ m by omega)
    (f := fun i q => sign k * N.eval _ (endpoint D x l k i) (U η q)) fun i q hq => ?_
  exact (delay hd hC hx hZ hU l k i q).trans_eq (by rw [show l+k+i+q = m by omega])

theorem subtotal (m : ℕ) (ht : 8*Z*|t| ≤ 1/2) :
    ‖remainder D U x t (m+1)‖ ≤ |t| * (Z^X.card * P) * ((1:ℝ)/2)^m := by
  have hz := zero_le_one.trans ((D.unitCost_one hC).trans hZ)
  rw [remainder,norm_mul,norm_pow,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (collateral hd hC hx hZ hP hU m) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) ht _) (by positivity))
  rw [pow_succ,mul_pow (8*Z) |t|]
  exact le_of_eq (by ring)

theorem budget_sum (s : Finset ℕ) (ht : 8*Z*|t| ≤ 1/2) :
    ‖∑ m ∈ s, remainder D U x t (m+1)‖ ≤ |t| * (Z^X.card * P) * 2 := by
  have hz := zero_le_one.trans ((D.unitCost_one hC).trans hZ)
  refine (norm_sum_le ..).trans ((sum_le_sum fun m _ => subtotal hd hC hx hZ hP hU m ht).trans ?_)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left
    ((hasSum_geometric_two.summable.sum_le_tsum s (fun i _ => by positivity)).trans_eq
      hasSum_geometric_two.tsum_eq) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel
end
