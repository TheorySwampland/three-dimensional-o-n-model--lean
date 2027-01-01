module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Ring.Reduction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Chart.Length
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Dimensionless radial variables, with separate scales for the
source center and the moving probe. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Radial

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Source.Gate (width width_pos)
open scoped Topology

variable {t s u R q a r L : ℝ} {x : Point 2}

structure Variables (L u q r : ℝ) : Prop where
  time : u ∈ Icc (0:ℝ) 1
  span : 1 ≤ L
  positive : 0 < r
  nonneg : 0 ≤ q
  lower : r^2 ≤ 4*L^2*q
  upper : L^2*q ≤ r^2

theorem Region.variables (e : Region s u R x) :
    Variables (Profile.span s) u (Q s x) (length s ‖x‖) := by
  have hs := e.curve
  have hw := width_pos hs
  have hr := sqrt_pos.mpr hs
  have he : Profile.span s ^ 2 * Q s x = Source.quadratic x / Source.Gate.width s ^ 2 := by
    rw [Profile.span,inv_pow,mul_pow,Real.sq_sqrt hs.le,Q]
    field_simp
  refine ⟨e.time,Profile.span_one hs,e.active,Q_nonneg hs.le x,?_,?_⟩
  · rw [mul_assoc,he,length,div_pow,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (Source.Lattice.quadratic_lower x) (sq_nonneg _)
  rw [he,length,div_pow]
  exact div_le_div_of_nonneg_right (quadratic_norm _) (sq_nonneg _)

def amount (r u q : ℝ) :=
  (1+r*speed u q)^3 * speed u q^3 * r / (1+u^2*q) * reserve r * thin (r*speed u q)

theorem Region.amount_bound (e : Region s u R x) :
    weight s u R x ≤ (10^20)^3 * amount (length s ‖x‖) u (Q s x) := by
  have hh := e.active
  have hs := e.positive_speed
  have hq := Q_nonneg e.curve.le x
  have hp := count_pos e.curve e.time.1 e.positive
  have hc : 10^12*count s u R ≤ 10^20*(1+length s ‖x‖*speed u (Q s x)) := by
    linarith only [e.count_le]
  have hu := one_pos.trans_le (reserve_one hh.le)
  have ht : 0 ≤ thin (length s ‖x‖*speed u (Q s x)) := by unfold thin; positivity
  unfold weight radialCost amount
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc 3)
      (pow_pos hs _).le) hh.le) (by positivity)) hu.le) ht).trans_eq ?_
  ring

namespace Variables

variable (h : Variables L u q r)
include h

theorem unit : 0 < L := zero_lt_one.trans_le h.span

theorem fast : 0 < speed u q := speed_pos h.time.1 h.nonneg

theorem slow : speed u q ≤ 1 := (speed_range h.time h.nonneg).2

theorem track : u ≤ speed u q := (speed_range h.time h.nonneg).1

theorem moving : 0 < r*speed u q := mul_pos h.positive h.fast

theorem numerator : 1 ≤ 1+u^2*q :=
  le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) h.nonneg)

theorem denominator : 1 ≤ 1+u*q :=
  le_add_of_nonneg_right (mul_nonneg h.time.1 h.nonneg)

theorem square : q ≤ r^2 := (le_mul_of_one_le_left h.nonneg
  (one_le_pow₀ h.span)).trans h.upper

theorem low (hr : r ≤ 1) : 1/2 ≤ speed u q := by
  rw [speed,le_div_iff₀ (one_pos.trans_le h.denominator)]
  have ht := (mul_le_of_le_one_left h.nonneg h.time.2).trans
    (h.square.trans (pow_le_one₀ h.positive.le hr))
  linarith only [ht,h.numerator]

theorem high (hr : 1 ≤ r) : 1/2 ≤ r*speed u q := by
  rcases le_total 1 (r*u) with he|he
  · linarith only [he,mul_le_mul_of_nonneg_left h.track h.positive.le]
  rw [speed,← mul_div_assoc,le_div_iff₀ (one_pos.trans_le h.denominator)]
  linarith only [hr,mul_le_mul_of_nonneg_left h.square h.time.1,
    mul_le_mul_of_nonneg_right he h.positive.le,
    mul_le_mul_of_nonneg_left h.numerator h.positive.le]

theorem peripheral (hr : 1 ≤ r) : thin (r*speed u q) ≤ 3 := by
  have hp := h.moving
  apply (rpow_le_self_of_one_le
    (le_add_of_nonneg_right (inv_pos.mpr hp).le) (by norm_num : (1:ℝ)/8 ≤ 1)).trans
  have hh : (r*speed u q)⁻¹ ≤ 2 := by
    rw [← one_div,div_le_iff₀ hp]
    linarith only [h.high hr]
  linarith only [hh]

end Variables
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Radial
end
