module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Gate.Result
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A compact positive curvature interval and a compact annulus
provide common bounds on the dilation, speed and sensor width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Fixed

open Real Set Metric
open Motion
open Final.Raw (Tile Patch)
open QFTInfra.Foundation (Point)

variable {t s u K A B : ℝ} {x y : Point 2}

structure Bench (K t s u : ℝ) (x : Point 2) : Prop where
  high : 1 ≤ K
  time : t ∈ Icc (0:ℝ) 1
  curve : s ∈ Icc K⁻¹ K
  motion : u ∈ Icc (0:ℝ) 1
  location : ‖x‖ ∈ Icc K⁻¹ K

def size (K : ℝ) := exp 1 * (1+K*K^2) * K

theorem size_large (hK : 1 ≤ K) : 1 ≤ size K := by
  have hk := zero_lt_one.trans_le hK
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_exp zero_le_one) (le_add_of_nonneg_right (by positivity))) hK

theorem sqrt_bounds (hk : 1 ≤ K) (hs : s ∈ Icc K⁻¹ K) : √s ∈ Icc K⁻¹ K := by
  have hp := zero_lt_one.trans_le hk
  have hi := inv_pos.mpr hp
  constructor
  · exact (le_sqrt hi.le (hi.le.trans hs.1)).mpr (le_trans
      (by rw [sq]; exact mul_le_of_le_one_right hi.le (inv_le_one_of_one_le₀ hk)) hs.1)
  exact (sqrt_le_iff.mpr ⟨hp.le,hs.2.trans
    (by rw [sq]; exact le_mul_of_one_le_right hp.le hk)⟩)

theorem width_bounds (hk : 1 ≤ K) (hs : s ∈ Icc K⁻¹ K) :
    Gate.width s ∈ Icc K⁻¹ 1 := by
  have hp := zero_lt_one.trans_le hk
  have h := sqrt_bounds hk hs
  exact ⟨le_min (inv_le_one_of_one_le₀ hk) (by
    simpa only [one_div] using one_div_le_one_div_of_le ((inv_pos.mpr hp).trans_le h.1) h.2),
    min_le_left ..⟩

namespace Bench

variable (h : Bench K t s u x)
include h

theorem positive : 0 < K := zero_lt_one.trans_le h.high

theorem curvature : 0 < s := (inv_pos.mpr h.positive).trans_le h.curve.1

theorem dilation : 1 ≤ D s x ∧ exp t * D s x ≤ exp 1 * (1+K*K^2) := by
  have hp := h.curvature
  refine ⟨le_add_of_nonneg_right (Q_nonneg hp.le x),?_⟩
  have hk := h.positive
  have hu := (quadratic_norm x).trans (pow_le_pow_left₀ (norm_nonneg _) h.location.2 2)
  have hf := mul_le_mul h.curve.2 hu (quadratic_nonneg x) hk.le
  exact mul_le_mul (exp_le_exp.mpr h.time.2) (add_le_add le_rfl hf)
    (D_pos hp.le x).le (exp_pos _).le

theorem ratio (hv : B ∈ Icc (0:ℝ) 1) :
    exp t * (D s x/(1+B*Q s x)) ∈ Icc (1:ℝ) (exp 1 * (1+K*K^2)) := by
  have hh := Q_nonneg h.curvature.le x
  have hp : 1 ≤ 1+B*Q s x := le_add_of_nonneg_right (mul_nonneg hv.1 hh)
  refine ⟨one_le_mul_of_one_le_of_one_le (one_le_exp h.time.1)
    ((one_le_div (one_pos.trans_le hp)).mpr (add_le_add le_rfl
      (mul_le_of_le_one_left hh hv.2))),?_⟩
  exact (mul_le_mul_of_nonneg_left (div_le_self (D_pos h.curvature.le x).le hp)
    (exp_pos _).le).trans h.dilation.2

theorem speed : exp t * J s x u ∈ Icc (1:ℝ) (size K) := by
  have hv := h.ratio h.motion
  exact ⟨hv.1,hv.2.trans (le_mul_of_one_le_right (zero_le_one.trans
    (hv.1.trans hv.2)) h.high)⟩

theorem scale : Gate.scale t s u x ∈ Icc K⁻¹ (size K) := by
  have hu : u^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg _,pow_le_one₀ h.motion.1 h.motion.2⟩
  have hv : exp t * U s x u ∈ Icc (1:ℝ) (exp 1 * (1+K*K^2)) := h.ratio hu
  have hw := width_bounds h.high h.curve
  rw [Gate.scale,mul_right_comm]
  exact ⟨hw.1.trans (le_mul_of_one_le_left (Gate.width_pos h.curvature).le hv.1),
    mul_le_mul hv.2 (hw.2.trans h.high) (Gate.width_pos h.curvature).le
      (zero_le_one.trans (hv.1.trans hv.2))⟩

theorem extent : breadth t s x u ≤ size K := by
  have hs : 1 ≤ slot (atPoint s x) u :=
    le_add_of_nonneg_right (mul_nonneg h.motion.1 (quadratic_nonneg _))
  refine (div_le_self (chartScale_pos t h.curvature x).le (one_le_pow₀ hs)).trans ?_
  have hp := sqrt_bounds h.high h.curve
  have hj := h.dilation.2
  have hi : (√s)⁻¹ ≤ K := by
    simpa only [one_div,inv_inv] using one_div_le_one_div_of_le (inv_pos.mpr h.positive) hp.1
  rw [chartScale,exp_shiftTime t h.curvature.le,div_eq_mul_inv]
  exact mul_le_mul hj hi (by positivity) ((mul_pos (exp_pos _) (D_pos h.curvature.le _)).le.trans hj)

end Bench
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Fixed
end
