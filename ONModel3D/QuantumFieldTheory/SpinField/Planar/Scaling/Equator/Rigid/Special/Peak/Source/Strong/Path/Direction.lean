module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Path.Shape
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The scaled direction has a common Lipschitz bound at every
endpoint inside the comparison ball. Both nearby points remain
in the region where the cutoff is one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (cut cut_mem cut_zero cut_one cut_smooth cut_compact PositiveSource)
open Expansion (affine)
open scoped Topology Classical

namespace Centered

variable {d L R D t : ℝ} {n k : ℕ} {x y : Point 2}

theorem quadratic_dist (hR : 1 ≤ R) (hx : ‖x‖ ≤ R+2) (hy : ‖y‖ ≤ R+2) :
    |quadratic x - quadratic y| ≤ 6*R * dist x y := by
  have hp := zero_lt_one.trans_le hR
  rw [Motion.quadratic_dot,Motion.quadratic_dot,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
  unfold dotProduct
  rw [← Finset.sum_sub_distrib,div_le_iff₀ (by norm_num : (0:ℝ)<4)]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum
    (g := fun _ => dist x y * (6*R)) (fun i _ => ?_)).trans ?_)
  · have he : |x i-y i| ≤ dist x y := by
      rw [← Real.norm_eq_abs,dist_eq_norm]
      exact norm_le_pi_norm (x-y) i
    have h₁ := (norm_le_pi_norm x i).trans hx
    have h₂ := (norm_le_pi_norm y i).trans hy
    rw [Real.norm_eq_abs] at h₁ h₂
    rw [← sq,← sq,show x i^2 - y i^2 = (x i-y i)*(x i+y i) by ring,abs_mul]
    exact mul_le_mul he ((abs_add_le ..).trans (by linarith)) (abs_nonneg _) dist_nonneg
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  nlinarith only [mul_nonneg hp.le (dist_nonneg (x := x) (y := y))]

def base (R : ℝ) := cut (12*R^2)

def direction (d L R : ℝ) (k : ℕ) (x : Point 2) := base R x * (2 * drop d L x / R^k)

theorem central (hR : 1 ≤ R) (hx : ‖x‖ ≤ R+2) : base R x = 1 :=
  cut_one (by have := zero_lt_one.trans_le hR; positivity) (by nlinarith)

theorem varies (hd : d ∈ Icc 2 3) (hL : 0 < L) (hR : 1 ≤ R)
    (hk : 1 ≤ k) (ht : |t| ≤ 1) (hx : ‖x‖ ≤ R+2) (hy : ‖y‖ ≤ R+2) :
    |affine (base R) (direction d L R k) t x - affine (base R) (direction d L R k) t y| ≤
      200*dist x y := by
  have hr := zero_lt_one.trans_le hR
  have he : R ≤ R^k := le_self_pow₀ hR (by omega)
  simp only [affine,Pi.add_apply,Pi.smul_apply,smul_eq_mul,direction,
    central hR hx,central hR hy,one_mul,add_sub_add_left_eq_sub]
  rw [← mul_sub,← sub_div,← mul_sub,abs_mul,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_pos (by positivity : 0<R^k)]
  refine (mul_le_of_le_one_left (by positivity) ht).trans ?_
  rw [div_le_iff₀ (by positivity)]
  have hq := (drop_dist hd hL x y).trans
    (mul_le_mul_of_nonneg_left (quadratic_dist hR hx hy) (by norm_num))
  nlinarith only [hq,mul_le_mul_of_nonneg_left he (dist_nonneg (x := x) (y := y)),
    mul_nonneg hr.le (dist_nonneg (x := x) (y := y))]

end Centered

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong
end
