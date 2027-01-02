module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Forward
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Uniform control of the whole forward table follows by applying the derivative estimate to a single Dirac mass with no private penalty. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Network Network.Flow Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open scoped Classical Topology

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {X : Finset Site} {B t z : ℝ} {α : ℂ}
    {D : Record F W η θ B X} {T : Reading W} {x : ℕ → N W}

open Real (exp)

theorem ordinary_charge (D : Record F W η θ B X) : 0 ≤ charge B 1 η θ := by
  rw [charge,inv_one,one_mul]
  exact mul_nonneg (by norm_num) (zero_le_one.trans D.reverseCost_one)

theorem forecast_bound (hs : D.Scaled T) (hv : D.Velocity T) (k : ℕ) :
    ‖T θ k‖ ≤ ‖T η 0‖ * coefficient (charge B 1 η θ) X.card k := by
  have hc := ordinary_charge D
  have hq : 0 ≤ coefficient (charge B 1 η θ) X.card k := by
    unfold coefficient
    positivity
  have hp (w : W) : |Slot.price F η.val (D.graph w) * T η 0 w| ≤
      ‖T η 0‖ * ((1:ℝ)⁻¹)^(D.used w) * Slot.price F η.val (D.graph w) := by
    rw [abs_mul,abs_of_pos (Slot.price_pos ..),inv_one,one_pow,mul_one,
      mul_comm ‖T η 0‖,← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (Table.norm_eval_le _ _) (Slot.price_pos ..).le
  refine (Table.norm_le (mul_nonneg (norm_nonneg _) hq)).mpr fun w => ?_
  have hw : N.dirac w ∈ grade D.used (D.used w) := by
    intro f hf
    rw [N.eval_dirac]
    exact hf w le_rfl
  have h := forward one_pos le_rfl (norm_nonneg _) hs hv hp (N.dirac w) hw le_rfl k
  rw [N.eval_dirac,inv_one,one_pow,mul_one] at h
  rw [Real.norm_eq_abs]
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (norm_nonneg _) (N.norm_dirac_le w)) hq)

theorem forecast_summable (hs : D.Scaled T) (hv : D.Velocity T)
    (ht : exp (2 * charge B 1 η θ * |t|) ≤ 3/2) :
    Summable fun k => ‖t^k • T θ k‖ := by
  have hh := hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (3/4:ℝ)) (by norm_num)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    (hh.mul_left (‖T η 0‖ * exp (2 * charge B 1 η θ * |t| * X.card))).summable
  rw [norm_smul,norm_pow,Real.norm_eq_abs,mul_comm (|t|^k),mul_assoc ‖T η 0‖]
  refine (mul_le_mul_of_nonneg_right (forecast_bound hs hv k) (pow_nonneg (abs_nonneg t) k)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (coefficient_bound (ordinary_charge D) (abs_nonneg t) ht _ _) (norm_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
