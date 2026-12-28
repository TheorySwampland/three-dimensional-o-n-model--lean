module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Fee
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Error in a likelihood and a centered trial numerator after clipping -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

namespace Joint

open Signs Signs.Tail

variable (X : ℝ) (D : Finset White.Tag) (A : Finset Tag) (σ : Channel.Field)
    (p : Output)

def signedValue : ℝ := Signs.product A p.2 σ * gaussian X D p.1 σ

theorem signed_continuous : Continuous fun τ => signedValue X D A τ p :=
  (continuous_product A p.2).mul
    ((continuous_finsetSum D fun j _ => (White.continuous_entry X j).comp
      (continuous_id.prodMk (continuous_const (y := p.1)))).rexp)

variable {q : ℕ}

theorem gap (hq : 2 ≤ q) :
    |signedValue X D A σ p - likelihood X D A σ p| ≤
      likelihood X D A σ p * Tail.loss A q σ := by
  have hp : 0 ≤ gaussian X D p.1 σ := (Real.exp_pos _).le
  rw [signedValue,likelihood,← sub_mul,abs_mul,abs_of_nonneg hp,mul_right_comm _ _ (Tail.loss A q σ)]
  exact mul_le_mul_of_nonneg_right (product_error hq A ((σ,p.1),p.2)) hp

def residual (g f : Channel.Field → ℝ) : ℝ :=
  (g σ * likelihood X D A σ p - g σ) - (f σ * signedValue X D A σ p - f σ)

theorem residual_le (hq : 2 ≤ q) {g f : Channel.Field → ℝ} {t : ℝ}
    (he : |g σ - f σ| ≤ t) (hf : |f σ| ≤ 1 + t) :
    |residual X D A σ p g f| ≤
      (likelihood X D A σ p + 1) * (t + (1+t) * Tail.loss A q σ) := by
  let K := likelihood X D A σ p
  let R := signedValue X D A σ p
  have hk : 0 ≤ K := (likelihood_pos ..).le
  have hh : |K - 1| ≤ K + 1 := by
    simpa only [abs_of_nonneg hk,abs_one] using abs_sub K 1
  have hr : |K - R| ≤ (K + 1) * Tail.loss A q σ := by
    rw [abs_sub_comm]
    exact (gap X D A σ p hq).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (loss_nonneg ..))
  have heq : residual X D A σ p g f =
      (g σ - f σ) * (K - 1) + f σ * (K - R) := by
    unfold residual K R
    ring
  rw [heq]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  apply le_trans (add_le_add
    (mul_le_mul he hh (abs_nonneg _) ((abs_nonneg _).trans he))
    (mul_le_mul hf hr (abs_nonneg _) ((abs_nonneg _).trans hf)))
  unfold K
  exact le_of_eq (by ring)

theorem old_error (hq : 2 ≤ q) :
    |residual X D A σ p (fun _ => 1) (fun _ => 1)| ≤ cost X D A A q σ p := by
  have h := residual_le X D A σ p hq (g := fun _ => 1) (f := fun _ => 1)
    (t := 0) (by norm_num) (by norm_num)
  simpa only [cost,zero_add,add_zero,one_mul] using h

theorem trial_error {j : Tag} (hj : j ∉ A) (hq : 2 ≤ q) (i : Fin 2) :
    |residual X D A σ p (Tail.clipped j i) (leg j i)| ≤ cost X D A (insert j A) q σ p := by
  rw [cost,loss_insert hj]
  apply residual_le X D A σ p hq _ (leg_bound hq j i σ)
  rw [abs_sub_comm]
  linarith [clip_error hq j i σ,penalty_nonneg j q σ]

end Joint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
