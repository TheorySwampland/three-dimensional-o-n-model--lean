module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Threshold.Unit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The centered carried probe is one bounded multiple of a valid
unit test. Its cost may depend on the fixed width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Fixed.Threshold

open Real Set Metric
open Motion
open Final.Raw (Tile Patch)
open QFTInfra.Foundation (Point radius)
open Critical NonGaussian Stress.Fixed MeasureTheory Filter
open Source.Lattice (Window)
open Equator.Quiet.Profile.Insertion (Frame cut cut_one cut_mem cut_smooth cut_compact cut_zero)
open Final.Moment (Test Shape Range Weight Minor Suitable readWeighted)
open scoped Topology

variable {t s u h K A B n ε C b R : ℝ} {x y z q : Point 2}
    {F : Frame} {w : Window}

def charge (K h C : ℝ) :=
  (limit K h)^3 * (2*C+C*limit K h*large K)

theorem charge_pos (hK : 1 ≤ K) (hh : 0 < h) (hc : 1 ≤ C) :
    0 < charge K h C := by
  have := zero_lt_one.trans_le hc
  have := limit_pos hK hh
  have := zero_lt_one.trans_le (hK.trans (large_le hK))
  unfold charge
  positivity

theorem probe (e : Bench K t s u x) (a : Side K A)
    (hh : h ∈ Ioc (0:ℝ) (min A (1/100))) (hx : h ≤ ‖atPoint s x‖)
    (hc : 1 ≤ C) (hm : Modulus C) :
    ∃ d ∈ Ioc (0:ℝ) (charge K h C), ∃ g,
      Test (Gate.scale t s u x) (center t s u x) g ∧
      probeFactor t s x u • Lattice.direction t s h x u = d • g := by
  let r := h*breadth t s x u
  let B := Gate.scale t s u x
  let q := skew (atPoint s x) u h
  let y := moving t s x u
  have hp := e.patch a hh
  have hr : 0 < r := mul_pos hh.1 (breadth_pos _ e.curvature _ e.motion.1)
  have hb : 0 < B := hp.unit
  have hd : 12*r ≤ B := (mul_le_mul_of_nonneg_right (by norm_num : (12:ℝ) ≤ 1000)
    hr.le).trans hp.narrow
  have hq : ‖q‖ ≤ 1/100 := (skew_bound _ e.motion hh.1.le).trans (hh.2.trans (min_le_right ..))
  have hC := zero_lt_one.trans_le hc
  have ht := cost_pos hC hb hr
  refine ⟨r⁻¹^3 * cost C B r,⟨by positivity,?_⟩,test C B r q y,
    test_bound hc hm hq hb hr hd y,?_⟩
  · have hv := limit_le e hh.1
    have he : B ≤ large K :=
      (show (patch A t s u h x).Band K from ⟨e.high,e.time,e.curve,e.location.2⟩).scale_upper
    exact mul_le_mul (pow_le_pow_left₀ (inv_pos.mpr hr).le hv 3)
      (add_le_add_right (mul_le_mul (mul_le_mul_of_nonneg_left hv hC.le) he
        hb.le (mul_nonneg hC.le (limit_pos e.high hh.1).le)) _)
      ht.le (pow_nonneg (limit_pos e.high hh.1).le _)
  funext z
  rw [Pi.smul_apply,smul_eq_mul,centered_sensor t e.curvature e.motion
    ⟨hh.1,hh.2.trans (min_le_right ..)⟩ hx,Pi.smul_apply,smul_eq_mul,test]
  change r⁻¹^3 * Motion.localKernel q (r⁻¹ • (z-y)) = _
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Fixed.Threshold
end
