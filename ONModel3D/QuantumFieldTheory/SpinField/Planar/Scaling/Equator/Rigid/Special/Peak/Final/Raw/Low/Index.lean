module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Charge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A common inverse curvature ceiling is used at neighboring
curvatures. The cutoff exponent is fixed before the screening order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Raw.Radial (Data)
open scoped Topology

variable {d : Data} {u R ℓ : ℝ} {x v : Point 2}


variable {s τ Y Z k a H D C J K ε A A' : ℝ} {m : ℕ}

def tail (R : ℝ) := if R ≤ 1 then R^(1/16:ℝ) else R^(-(1/16:ℝ))

theorem tail_pos (hr : 0 < R) : 0 < tail R := by unfold tail; split <;> positivity

theorem tail_large (hr : 1 ≤ R) : tail R = R^(-(1/16:ℝ)) := by
  rcases hr.eq_or_lt with he|he
  · rw [← he,tail,ite_eq_left le_rfl,one_rpow,one_rpow]
  rw [tail,ite_eq_right he.not_ge]

def ceiling (ℓ k : ℝ) := ℓ^(k+1)

structure Index (s ℓ k : ℝ) : Prop where
  large : 10^9 ≤ ℓ
  curve : 0 < s
  exact_power : ℓ^k = s⁻¹
  order : 16 ≤ k

namespace Index

variable (h : Index s ℓ k)
include h

theorem one : 1 ≤ ℓ := by linarith only [h.large]
theorem positive : 0 < ℓ := one_pos.trans_le h.one

theorem curvature : s*ℓ^4 ≤ 1/10000 := by
  have hl : (10000:ℝ) ≤ ℓ := by linarith only [h.large]
  have hh : ℓ^4*10000 ≤ s⁻¹ := by
    rw [← h.exact_power]
    refine (mul_le_mul_of_nonneg_left hl (pow_nonneg h.positive.le 4)).trans ?_
    rw [← pow_succ,← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le h.one (by norm_num; linarith only [h.order])
  rw [le_inv_comm₀ (by have := h.positive; positivity) h.curve] at hh
  have := mul_le_mul_of_nonneg_left hh (pow_nonneg h.positive.le 4)
  calc
    s*ℓ^4 = ℓ^4*s := mul_comm ..
    _ ≤ ℓ^4*(ℓ^4*10000)⁻¹ := this
    _ = _ := by have := h.positive; field_simp

theorem upper : s ≤ 1 :=
  (le_mul_of_one_le_right h.curve.le (one_le_pow₀ h.one)).trans
    (h.curvature.trans (by norm_num))

theorem major : 1 ≤ ceiling ℓ k := one_le_rpow h.one (by linarith only [h.order])

theorem above (hl : s/2 ≤ τ) : τ⁻¹ ≤ ceiling ℓ k := by
  have hs := h.curve
  rw [← one_div τ]
  refine (one_div_le_one_div_of_le (by positivity) hl).trans ?_
  rw [one_div,inv_div,div_eq_mul_inv,ceiling,rpow_add h.positive,
      h.exact_power,rpow_one,mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith only [h.large]) (by positivity)

theorem length (hl : s/2 ≤ τ) (hu : τ ≤ s) :
    ℓ ≤ Profile.span τ ∧ Profile.span τ ≤ ceiling ℓ k := by
  have ht := (half_pos h.curve).trans_le hl
  have ht' := hu.trans h.upper
  rw [span_eq ht ht']
  constructor
  · rw [← one_div,le_div_iff₀ (sqrt_pos.mpr ht),← sq_le_sq₀
      (by have := h.positive; positivity) zero_le_one,mul_pow,Real.sq_sqrt ht.le,mul_comm]
    exact ((mul_le_mul hu (pow_le_pow_right₀ h.one (by decide : 2 ≤ 4))
      (sq_nonneg ℓ) h.curve.le).trans h.curvature).trans (by norm_num)
  exact ((inv_le_inv₀ (sqrt_pos.mpr ht) ht).mpr
    (le_sqrt_of_sq_le (by rw [sq]; exact mul_le_of_le_one_right ht.le ht'))).trans (h.above hl)

theorem trade {e t : ℝ} (he : e ≤ k*t) : ℓ^e*s^t ≤ 1 := by
  have hi := rpow_le_rpow_of_exponent_le h.one he
  rw [rpow_mul h.positive.le,h.exact_power,inv_rpow h.curve.le] at hi
  exact (mul_le_mul_of_nonneg_right hi (rpow_nonneg h.curve.le _)).trans_eq
    (inv_mul_cancel₀ (rpow_pos_of_pos h.curve t).ne')

theorem payment {e : ℝ} (he : (k+1)*e+k ≤ (m:ℝ)) :
    ceiling ℓ k ^ e / ℓ^m ≤ s := by
  rw [div_le_iff₀ (pow_pos h.positive _),← div_le_iff₀' h.curve,div_eq_mul_inv,
    ← h.exact_power,ceiling,← rpow_mul h.positive.le,← rpow_add h.positive,← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le h.one he

end Index
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low
end
