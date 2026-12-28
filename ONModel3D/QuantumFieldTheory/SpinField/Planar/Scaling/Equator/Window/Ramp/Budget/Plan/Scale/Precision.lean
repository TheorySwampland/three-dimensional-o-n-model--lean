module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Stop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Actual precision on a pair of integer radii. The multiplicative
law holds through every intermediate radius, with no rounding loss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale

open Filter NonGaussian Threshold Qualification

def precision (α : ℝ) (ν : State) (R r : ℕ) :=
  ((R:ℝ)/r)^(2 * epsilon α) * (relative ν r / relative ν R)

variable {ν : State} {α C N h : ℝ} {r R s j : ℕ}

theorem ratio_eq (R j : ℕ) : ratio R j = (R:ℝ)/↑((2:ℕ)^j) := by
  rw [ratio,Nat.cast_pow,Nat.cast_two]

theorem precision_pos (hν : IsFreeBoundaryState betaChi ν) (α : ℝ) (hr : 1 ≤ r) (hR : 1 ≤ R) :
    0 < precision α ν R r := by
  have ht := div_pos (Nat.cast_pos.mpr hR : 0 < (R:ℝ)) (Nat.cast_pos.mpr hr)
  exact mul_pos (Real.rpow_pos_of_pos ht _)
    (div_pos (relative_pos hν _) (relative_pos hν _))

theorem precision_mul (hν : IsFreeBoundaryState betaChi ν) (α : ℝ) (hs : 1 ≤ s) (R r : ℕ) :
    precision α ν R s * precision α ν s r = precision α ν R r := by
  have ht : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  unfold precision
  rw [mul_mul_mul_comm,← Real.mul_rpow (by positivity) (by positivity),
    div_mul_div_cancel₀ ht.ne',mul_comm (relative ν s / relative ν R),
    div_mul_div_cancel₀ (relative_pos hν s).ne']

theorem precision_eq (hν : IsFreeBoundaryState betaChi ν) (α : ℝ) (hr : 1 ≤ r)
    (hn : 1 < (R:ℝ)/r) :
    precision α ν R r = ((R:ℝ)/r) ^ (m α (Q ν r ((R:ℝ)/r)) (D ν r ((R:ℝ)/r))) := by
  have ht := zero_lt_one.trans hn
  have hb := div_pos (amplitude_pos hν r) (amplitude_pos hν R)
  have hg := div_pos (axial_pos hν r) (axial_pos hν R)
  rw [precision,relative_ratio,m,d,Q,D,radius_one hr,
    show ∀ x y : ℝ, x + epsilon α - y + epsilon α = 2 * epsilon α + (x-y) by
      intro x y; ring,Real.rpow_add ht,Real.rpow_sub ht,Real.rpow_logb ht hn.ne' hb,
      Real.rpow_logb ht hn.ne' hg]

theorem precision_dyadic (hν : IsFreeBoundaryState betaChi ν) (α : ℝ) (hn : 1 < ratio R j) :
    precision α ν R (2^j) = ratio R j ^
      (m α (Q ν (2^j) (ratio R j)) (D ν (2^j) (ratio R j))) := by
  rw [ratio_eq] at hn ⊢
  exact precision_eq hν α (one_le_pow₀ one_le_two) hn

namespace Growth

variable (a : Growth ν α C)
include a

theorem precision_bound (hr : 1 ≤ r) (hR : r ≤ R) :
    ((R:ℝ)/r)^α ≤ C * precision α ν R r ∧
      precision α ν R r ≤ C^2 * ((R:ℝ)/r) := by
  have ht := (one_le_div (Nat.cast_pos.mpr hr : 0 < (r:ℝ))).mpr (Nat.cast_le.mpr hR)
  have hp := zero_lt_one.trans_le ht
  have he := epsilon_pos a.pos
  constructor
  · exact (a.gain r R hr hR).trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (div_pos (relative_pos a.free _) (relative_pos a.free _)).le
        (Real.one_le_rpow ht (by positivity))) a.constant_pos.le)
  · refine (mul_le_mul_of_nonneg_left (a.relative_upper hr hR)
      (by positivity : 0 ≤ ((R:ℝ)/r)^(2 * epsilon α))).trans ?_
    rw [mul_left_comm,← Real.rpow_add hp]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le ht
      (by linarith only [epsilon_le a.pos a.small,a.pos])) (sq_nonneg _)

theorem double (hr : 1 ≤ r) : precision α ν (2*r) r ≤ 2 * C^2 := by
  have ht : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  refine (a.precision_bound hr (by omega : r ≤ 2*r)).2.trans_eq ?_
  rw [Nat.cast_mul,Nat.cast_two,mul_div_cancel_right₀ _ ht.ne',mul_comm]

theorem exact_bound (hn : 1 < ratio R j) (hh : 0 < h) (hf : h ≤ epsilon α)
    (hc : 4*C ≤ ratio R j ^ slack α h) :
    ratio R j ^ α ≤ precision α ν R (2^j) ∧ precision α ν R (2^j) ≤ ratio R j := by
  have b := a.profile (show 1 ≤ (2:ℕ)^j from one_le_pow₀ one_le_two) hn hh hf hc
  rw [precision_dyadic a.free α hn]
  exact ⟨Real.rpow_le_rpow_of_exponent_le hn.le b.m_bound.1,
    Real.rpow_le_self_of_one_le hn.le b.m_bound.2⟩

end Growth

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale
end
