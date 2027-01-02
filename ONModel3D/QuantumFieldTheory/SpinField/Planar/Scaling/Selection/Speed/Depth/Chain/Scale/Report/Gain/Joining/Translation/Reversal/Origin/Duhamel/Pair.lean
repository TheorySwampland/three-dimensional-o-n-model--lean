module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Coefficient
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Estimate one signed exterior summand after telescoping. The number of previous insertion slots costs only a linear factor in the order. -/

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

variable {C : ℝ} {d i j : ℕ}

theorem paired (hC : 0 ≤ C) (hx : ‖x i‖ ≤ C^(d+i)) (hT : ‖T η j‖ ≤ C^(d+j)) (t : ℝ) :
    ‖t^j * (t^i * N.eval _ (x i) (T η j))‖ ≤ |t|^(i+j) * C^(2*d+(i+j)) := by
  have hb := (N.norm_pair _ _).trans (mul_le_mul hx hT (norm_nonneg _) (by positivity))
  rw [norm_mul,norm_mul,norm_pow,norm_pow,Real.norm_eq_abs,← mul_assoc,mul_comm (|t|^j),
    ← pow_add,show 2*d+(i+j) = d+i+(d+j) by omega,pow_add C]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem entries_bound (hC : 0 ≤ C) (hx : ∀ i, ‖x i‖ ≤ C^(d+i))
    (hT : ∀ i, ‖T η i‖ ≤ C^(d+i)) (t : ℝ) (n : ℕ) :
    ‖collected T η x t n‖ ≤ ((n:ℝ)+1) * (|t|^n * C^(2*d+n)) := by
  rw [collected]
  refine (norm_sum_le ..).trans ?_
  have h : ∀ i ∈ range (n+1),
      ‖t^(n-i) * (t^i * N.eval _ (x i) (T η (n-i)))‖ ≤ |t|^n * C^(2*d+n) := by
    intro i hi
    have hh := mem_range.mp hi
    simpa only [Nat.add_sub_of_le (show i ≤ n by omega)] using!
      paired hC (hx i) (hT (n-i)) t
  simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ] using sum_le_sum h

theorem order_bound (hd : D.closed) (hs : D.Scaled T) (hu : D.Scaled U)
    (hv : Difference D T U) (hC : 0 ≤ C) (hx : ∀ i, ‖x i‖ ≤ C^(X.card+i))
    (hr : ∀ i, ‖D.reverse x i‖ ≤ C^(X.card+i))
    (hT : ∀ a i, ‖T a i‖ ≤ C^(X.card+i)) (t : ℝ) (n : ℕ) :
    ‖remainder D U x t n‖ ≤ ((n:ℝ)+2) * (|t|^n * C^(2*X.card+n)) := by
  have h : ‖t^n * N.eval _ (x n) (T θ 0)‖ ≤ |t|^n * C^(2*X.card+n) := by
    simpa only [pow_zero,one_mul,Nat.add_zero] using! paired hC (hx n) (hT θ 0) t
  rw [← coefficient hd hs hu hv]
  refine (norm_sub_le ..).trans ((add_le_add h (entries_bound hC hr (hT η) t n)).trans_eq ?_)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel
end
