module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Boost.Collar.Width
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The unit disk may be thickened before a bounded modular motion. A sufficiently thin common collar works at every time in the interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Observer

open Filter Set
open Real (exp log)
open scoped Topology
open Boost.Collar (angle distance positive coordinate square)
variable {b t p R r K : ℝ}

def width (p b : ℝ) := log (1-b^2) + log p - log (1-(p*b)^2)

def offset (p b : ℝ) := b + exp (width p b) * (-(p*b))

theorem buffer (hb : |b| < 1) (ht : |angle b| ≤ K+2)
    (hi : p ≤ 1 + Boost.Collar.gap K) : Boost.Collar.gap K ≤ 1-p*|b| := by
  have h := (le_div_iff₀ (by positivity : 0 < 2+|b|)).mp (distance hb ht)
  have h₁ := mul_le_mul_of_nonneg_right hi (abs_nonneg b)
  have h₂ := mul_le_mul_of_nonneg_left hb.le (positive K).le
  linarith only [h,h₁,h₂,mul_nonneg (positive K).le (abs_nonneg b)]

theorem size (hp : 1 ≤ p) (hb : |b| < 1) (hd : |p*b| < 1) :
    exp (width p b) = p*(1-b^2)/(1-(p*b)^2) := by
  rw [width,Real.exp_sub,Real.exp_add,Real.exp_log (square hb),
    Real.exp_log (zero_lt_one.trans_le hp),Real.exp_log (square hd),mul_comm]

theorem total (hp : 1 ≤ p) (hb : |b| < 1) (hd : |p*b| < 1) :
    exp (width p b) + |offset p b| = (p-|b|)/(1-p*|b|) := by
  have h₁ := square hd
  have h₂ : 0 < 1 - p*|b| := by
    rwa [sub_pos,← abs_of_nonneg (zero_le_one.trans hp),← abs_mul]
  have h₄ := h₁
  rw [mul_pow] at h₄
  have h₃ : offset p b = -(b*(p^2-1)/(1-(p*b)^2)) := by
    rw [offset,size hp hb hd]
    let d := 1 - (p*b)^2
    have hz : d ≠ 0 := h₁.ne'
    change b + p*(1-b^2)/d * (-(p*b)) = -(b*(p^2-1)/d)
    field_simp [hz]
    unfold d
    ring
  have hs : 0 ≤ p^2-1 := sub_nonneg.mpr (one_le_pow₀ hp)
  rw [size hp hb hd,h₃,abs_neg,abs_div,abs_mul,abs_of_nonneg hs,abs_of_pos h₁]
  field_simp
  rw [← sq_abs b]
  ring

theorem enclosing (hR : 1 < R) (hb : |b| < 1) (ht : |angle b| ≤ K+2)
    (hp : 1 ≤ p) (hi : p ≤ 1+Boost.Collar.gap K) (hm : 2*(p-1) ≤ (R-1)*Boost.Collar.gap K) :
    |p*b| < 1 ∧ exp (width p b) + |offset p b| ≤ R := by
  have h₁ := buffer hb ht hi
  have h₂ := (positive K).trans_le h₁
  have hd : |p*b| < 1 := by
    rw [abs_mul,abs_of_pos (zero_lt_one.trans_le hp)]
    exact sub_pos.mp h₂
  refine ⟨hd,?_⟩
  rw [total hp hb hd,div_le_iff₀ h₂]
  have h₃ := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hR.le)
  have h₄ := mul_le_mul_of_nonneg_left hb.le (sub_nonneg.mpr hp)
  linarith only [hm,h₃,h₄]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Observer
end
