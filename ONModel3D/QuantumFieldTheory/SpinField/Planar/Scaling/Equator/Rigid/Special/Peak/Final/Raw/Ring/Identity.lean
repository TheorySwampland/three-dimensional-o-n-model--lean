module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Ring.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact change of units in the volume-weighted angular coefficient.
The net power of the relative speed is three. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Radial

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Source.Gate (width width_pos)
open scoped Topology

variable {t s u h R q a b r L : ℝ} {x : Point 2}

def radialCost (s u R : ℝ) (x : Point 2) :=
  (10^12*count s u R)^3 * speed u (Q s x)^3 * length s ‖x‖ / (1+u^2*Q s x)

theorem width_curve (hs : 0 < s) : width s ^ 2*s ≤ 1 := by
  have ht := sqrt_pos.mpr hs
  have he : width s * √s ≤ 1 := by
    rw [← le_div_iff₀ ht,one_div]
    exact min_le_right ..
  have hw := width_pos hs
  simpa only [mul_pow,Real.sq_sqrt hs.le] using pow_le_one₀ (mul_pos hw ht).le he (n := 2)

namespace Region

variable (e : Region s u R x)
include e

theorem angular_pos : 0 < radialCost s u R x := by
  have hg := count_pos e.curve e.time.1 e.positive
  have hv := e.positive_speed
  have hr := e.active
  have hq := Q_nonneg e.curve.le x
  unfold radialCost
  positivity

theorem depth_curve :
    Q s x ≤ length s ‖x‖^2 := by
  have hw := width_pos e.curve
  rw [Q,length,div_pow,le_div_iff₀ (pow_pos hw _)]
  have hh := mul_le_mul_of_nonneg_left (quadratic_norm x) e.curve.le
  refine (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans ?_
  linarith only [mul_le_of_le_one_left (sq_nonneg ‖x‖) (width_curve e.curve)]

theorem scale_lower (ht : 0 ≤ t) : width s ≤ Source.Gate.scale t s u x := by
  have hh : 1 ≤ U s x u := by
    have hq := Q_nonneg e.curve.le x
    rw [Source.Motion.U,le_div_iff₀ (by positivity),one_mul,Source.Motion.D]
    exact add_le_add_right (mul_le_of_le_one_left hq (pow_le_one₀ e.time.1 e.time.2)) _
  exact (le_mul_of_one_le_left (width_pos e.curve).le (one_le_exp ht)).trans
    (le_mul_of_one_le_right (mul_pos (exp_pos _) (width_pos e.curve)).le hh)

theorem scale_upper (ht : t ≤ 1) :
    Source.Gate.scale t s u x ≤ exp 1 * (1+length s ‖x‖)^2 := by
  have he : U s x u ≤ (1+length s ‖x‖)^2 := by
    refine (div_le_self (D_pos e.curve.le x).le
      (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (Q_nonneg e.curve.le _)))).trans ?_
    unfold Source.Motion.D
    linarith only [e.depth_curve,e.active]
  exact mul_le_mul ((mul_le_of_le_one_right (exp_pos t).le (min_le_left ..)).trans
    (exp_le_exp.mpr ht)) he (U_pos e.curve.le _ _).le (exp_pos _).le

theorem loss_eq (t h : ℝ) :
    (panel t s u R h x).loss (Source.Gate.scale t s u x) =
      (1+width s/(extent s u R*speed u (Q s x)))^(1/8:ℝ) := by
  change (1+Source.Gate.scale t s u x/(extent s u R*(exp t*J s x u)))^(1/8:ℝ) = _
  have hu := U_pos e.curve.le x u
  have ha := e.positive_extent
  have hv := e.positive_speed
  rw [speed_product t e.curve e.time.1,Source.Gate.scale]
  congr 2
  field_simp

theorem coefficient (t h : ℝ) :
    R^3 * Angular.magnitude (panel t s u R h x) * (Source.Gate.scale t s u x ^ 2)⁻¹ *
      width s ^ 2 / (panel t s u R h x).factor =
    (width s ^ 2*s) * (width s)⁻¹ * radialCost s u R x := by
  have hw := width_pos e.curve
  have hu := U_pos e.curve.le x u
  have hq := Q_nonneg e.curve.le x
  have hd := D_pos e.curve.le x
  have hr := e.positive
  have hc := count_pos e.curve e.time.1 e.positive
  have hv := e.positive_speed
  simp only [Angular.magnitude,panel,Tile.factor,Source.Gate.scale,
    speed_product t e.curve e.time.1,radialCost,length,extent,exp_neg]
  unfold Source.Motion.U at hu ⊢
  field_simp

end Region
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Radial
end
