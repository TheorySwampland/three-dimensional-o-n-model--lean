module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Combine the change of source inside a positive shell and the
separation estimate outside it. The error after normalization is
uniform in the observation point up to the contact weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open scoped Topology

structure Comparison (f g : Point 2 → ℝ) (L R C c η : ℝ) (N : ℕ) : Prop where
  inside : ∀ x ≠ 0, radius x ≤ R →
    |f x - g x| ≤ C * (exp (-c * R) + R ^ N / L ^ 2) * max 1 (radius x ^ (η - 5))
  outside : ∀ x, R < radius x → radius x ^ 6 * |f x| ≤ C * exp (-c * R)

variable {r L R C c η U : ℝ} {N : ℕ} {f g : Point 2 → ℝ}

private theorem weight_bound (hr : 0 < r) (hrR : r ≤ R) (hR : 1 ≤ R) (hη : η ≤ 1) :
    max 1 (r ^ (η - 5)) ≤ R ^ 6 * contactWeight η r := by
  have hη' : η - 5 ≤ 0 := by linarith
  rw [contactWeight]
  split
  next hu =>
    have hl : 1 ≤ r ^ (η - 5) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hu hη'
    rw [max_eq_right hl]
    exact le_mul_of_one_le_left (zero_le_one.trans hl) (one_le_pow₀ hR)
  next hu =>
    have hl : r ^ (η - 5) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (not_le.mp hu).le hη'
    rw [max_eq_left hl, ← div_eq_mul_inv, one_le_div (pow_pos hr 6)]
    exact pow_le_pow_left₀ hr.le hrR _

private theorem change_inside (h : Comparison f g L R C c η N) (hL : 0 < L)
    (hR : 1 ≤ R) (hC : 0 ≤ C) (hη : η ≤ 1) (he : exp (-c * R) = 1 / L ^ 2)
    {x : Point 2} (hx : x ≠ 0) (hl : radius x ≤ R) :
    L * |f x - g x| ≤ 2 * C * (R ^ (N + 6) / L) * contactWeight η (radius x) := by
  have hR' := zero_lt_one.trans_le hR
  have hh := h.inside x hx hl
  rw [he] at hh
  have hle : 1 / L ^ 2 + R ^ N / L ^ 2 ≤ 2 * (R ^ N / L ^ 2) := by
    rw [two_mul]
    exact add_le_add (div_le_div_of_nonneg_right (one_le_pow₀ hR) (sq_nonneg _)) le_rfl
  have hw := weight_bound (Stress.Geometry.radius_pos hx) hl hR hη
  have hu := mul_le_mul (mul_le_mul_of_nonneg_left hle hC) hw
    (le_max_of_le_left zero_le_one) (by positivity)
  refine (mul_le_mul_of_nonneg_left (hh.trans hu) hL.le).trans_eq ?_
  rw [pow_add]
  field_simp

theorem Comparison.change (h : Comparison f g L R C c η N) (hg : Flat g U C c η)
    (hL : 0 < L) (hR : 1 ≤ R) (hC : 0 ≤ C) (hc : 0 < c) (hη : η ≤ 1)
    (he : exp (-c * R) = 1 / L ^ 2) (x : Point 2) (hx : x ≠ 0) :
    L * |f x - g x| ≤ 2 * C * (R ^ (N + 6) / L) * contactWeight η (radius x) := by
  rcases le_or_gt (radius x) R with hl | hl
  · exact change_inside h hL hR hC hη he hx hl
  have hr := Stress.Geometry.radius_pos hx
  have hb := (hg.decay x hx).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hl.le (neg_nonpos.mpr hc.le))) hC)
  have hu : radius x ^ 6 * |f x - g x| ≤ 2 * C / L ^ 2 := by
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (pow_nonneg hr.le 6)).trans ?_
    rw [mul_add]
    exact (add_le_add (h.outside x hl) hb).trans_eq (by rw [he]; ring)
  rw [contactWeight, ite_eq_right (not_le.mpr (hR.trans_lt hl)), ← div_eq_mul_inv]
  have hw := div_le_div_of_nonneg_right
    (le_mul_of_one_le_right (show 0 ≤ 2 * C by positivity) (one_le_pow₀ hR (n := N + 6)))
    hL.le
  rw [le_div_iff₀ (pow_pos hr 6), ← mul_div_assoc]
  rw [mul_right_comm, mul_assoc L]
  exact (mul_le_mul_of_nonneg_left hu hL.le).trans (le_trans (le_of_eq (by field_simp)) hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source
end
