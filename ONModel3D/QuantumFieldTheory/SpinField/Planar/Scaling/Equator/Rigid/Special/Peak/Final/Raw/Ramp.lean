module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Axis.Statement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Cut
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The three truncated linear factors in the diagonal test have a
uniform Lipschitz bound in the unit parameter box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame cut)

open scoped Topology

variable {t s u h B C A : ℝ} {x y z p : Point 2}

theorem product_change {a b c d B D p q : ℝ}
    (ha : |a| ≤ B) (hd : |d| ≤ D) (hp : |a-c| ≤ p) (hq : |b-d| ≤ q) :
    |a*b-c*d| ≤ B*q+p*D := by
  rw [show a*b-c*d = a*(b-d)+(a-c)*d by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul ha hq (abs_nonneg _) ((abs_nonneg _).trans ha))
    (mul_le_mul hp hd (abs_nonneg _) ((abs_nonneg _).trans hp))

private theorem piece (hx : ‖x‖ ≤ 1) (hz : ‖z‖ ≤ 1) (i : Fin 3) :
    |max (x i-z i) 0| ≤ 2 := by
  rw [abs_of_nonneg (le_max_right ..)]
  refine max_le ?_ zero_le_two
  have h₁ := (norm_le_pi_norm x i).trans hx
  have h₂ := (norm_le_pi_norm z i).trans hz
  rw [Real.norm_eq_abs] at h₁ h₂
  exact (le_abs_self _).trans ((abs_sub ..).trans ((add_le_add h₁ h₂).trans (by norm_num)))

theorem ramp_bound (hx : ‖x‖ ≤ 1) (hz : ‖z‖ ≤ 1) : |Axis.ramp x z| ≤ 8 := by
  have h₁ := mul_le_mul (piece hx hz 0) (piece hx hz 1) (abs_nonneg _) zero_le_two
  unfold Axis.ramp
  rw [Fin.prod_univ_three,abs_mul,abs_mul]
  exact (mul_le_mul h₁ (piece hx hz 2) (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem ramp_diff (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    |Axis.ramp x z-Axis.ramp y z| ≤ 12*‖x-y‖ := by
  have he (i : Fin 3) : |max (x i-z i) 0 - max (y i-z i) 0| ≤ ‖x-y‖ := by
    apply (abs_max_sub_max_le_abs ..).trans
    rw [sub_sub_sub_cancel_right,← Real.norm_eq_abs]
    exact norm_le_pi_norm (x-y) i
  have h₁ := product_change (piece hx hz 0) (piece hy hz 1) (he 0) (he 1)
  have h₂ := mul_le_mul (piece hx hz 0) (piece hx hz 1) (abs_nonneg _) zero_le_two
  rw [← abs_mul] at h₂
  rw [Axis.ramp,Axis.ramp,Fin.prod_univ_three,Fin.prod_univ_three]
  exact (product_change h₂ (piece hy hz 2) h₁ (he 2)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end
