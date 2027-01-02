module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Complex.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Terminal
import Mathlib.Tactic.Ring

/-! Record any fixed exponential price per activated site by adjusting both slot prices before the analytic radius is chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Fair

open Finset Real
open Translation.Reversal (feeAt)
open scoped Classical

variable {L : Finset SlotIndex} {H : ℝ}

theorem increased_fee (d C D : ℝ) (j : ℕ) {X : Finset Site} (hx : X.Nonempty) :
    exp (3*d*(X.card:ℝ)) * ‖feeAt C D j X‖ =
      ‖feeAt (exp (3*d)*C) (exp (3*d)*D) j X‖ := by
  have hx' := card_pos.mpr hx
  have he : exp (3*d*X.card) = exp (3*d)*exp (3*d)^(X.card-1) := by
    rw [mul_comm,Real.exp_natCast_mul,← pow_succ',Nat.sub_add_cancel hx']
  rw [feeAt,feeAt,he,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  simp only [mul_pow,abs_mul,abs_pow,abs_of_pos (Real.exp_pos _)]
  ring

theorem Complete.increase (h : Complete H L) (d C D : ℝ) :
    exp (3*d*(degree L:ℝ)) * payment C D L = payment (exp (3*d)*C) (exp (3*d)*D) L := by
  rw [payment,payment,degree,Nat.cast_sum,mul_sum,Real.exp_sum,← prod_mul_distrib]
  exact prod_congr rfl fun i hi => increased_fee d C D i.1 (h i hi).2.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Fair
end
