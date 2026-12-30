module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rescale the frame by a fixed factor and raise its relative
thickness to a fixed power. In these coordinates the two smaller
frames cost at most half the parent allowance, and the logarithmic
remainder decreases by the same factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Hinge

open Real Set

def width (l s : ℝ) := l * exp (-(s^16))
def cost (l s : ℝ) := s^16 * exp (-(s^16)) / l

structure Scale (ρ δ l₀ : ℝ) : Prop where
  ratio : ρ ∈ Ioc 0 1
  thin : 0 < δ
  shrink : 4*4^16*δ ≤ ρ
  range : l₀ ∈ Ioc 0 1

structure Size (δ l₀ l s : ℝ) : Prop where
  length : l ∈ Ioc 0 l₀
  one : 1 ≤ s
  thin : exp (-(s^16)) ≤ δ*l

variable {ρ δ l₀ l s : ℝ}

theorem Scale.small (h : Scale ρ δ l₀) : δ ≤ 1 := by
  linarith only [h.ratio.2,h.shrink]

theorem width_pos (hl : 0 < l) (s : ℝ) : 0 < width l s :=
  mul_pos hl (exp_pos _)

theorem Size.cost_pos (h : Size δ l₀ l s) : 0 < cost l s :=
  div_pos (mul_pos (pow_pos (zero_lt_one.trans_le h.one) _) (exp_pos _)) h.length.1

theorem Size.width_le (h : Size δ l₀ l s) : width l s ≤ δ*l^2 := by
  rw [width,sq,mul_left_comm δ]
  exact mul_le_mul_of_nonneg_left h.thin h.length.1.le

theorem Size.down (h : Size δ l₀ l s) (q : Scale ρ δ l₀) :
    exp (-((4*s)^16)) ≤ δ * exp (-(s^16)) := by
  have hu := h.thin.trans (mul_le_of_le_one_right q.thin.le (h.length.2.trans q.range.2))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hu (exp_pos _).le)
  rw [← exp_add,exp_le_exp,mul_pow]
  linarith only [show 0 ≤ s^16 from by positivity]

theorem Size.next (h : Size δ l₀ l s) (q : Scale ρ δ l₀) : Size δ l₀ (ρ*l) (4*s) := by
  have hρ := q.ratio
  refine ⟨⟨mul_pos hρ.1 h.length.1,
    (mul_le_of_le_one_left h.length.1.le hρ.2).trans h.length.2⟩,
    by linarith only [h.one],(h.down q).trans (mul_le_mul_of_nonneg_left ?_ q.thin.le)⟩
  exact h.thin.trans (mul_le_mul_of_nonneg_right (by linarith only [q.thin,q.shrink]) h.length.1.le)

theorem Size.drop (h : Size δ l₀ l s) (q : Scale ρ δ l₀) :
    4 * cost (ρ*l) (4*s) ≤ cost l s := by
  have hp := q.ratio.1
  have hl := h.length.1
  rw [cost,cost,← mul_div_assoc,div_le_div_iff₀ (by positivity) hl,mul_pow]
  have hu := (h.down q)
  have hx : 4*4^16 * exp (-((4*s)^16)) ≤ ρ * exp (-(s^16)) := by
    refine (mul_le_mul_of_nonneg_left hu (by norm_num : 0 ≤ (4:ℝ)*4^16)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right q.shrink (exp_pos _).le
  rw [mul_pow] at hx
  linarith only [mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ s^16*l)]

theorem Size.cost_eq (h : Size δ l₀ l s) :
    cost l s = width l s / l^2 * log (l / width l s) := by
  have hl := h.length.1
  have he : l / width l s = (exp (-(s^16)))⁻¹ := by
    rw [width,div_mul_eq_div_div,div_self hl.ne',one_div]
  rw [he,log_inv,log_exp,neg_neg,width,cost]
  field_simp

theorem Scale.fit {w : ℝ} (q : Scale ρ δ l₀) (hl : l ∈ Ioc 0 l₀)
    (hw : 0 < w) (hu : w ≤ δ*l^2) :
    ∃ s, Size δ l₀ l s ∧ w = width l s := by
  have hp := hl.1
  have hh₁ : l^2 ≤ l := by
    rw [sq]
    exact mul_le_of_le_one_right hp.le (hl.2.trans q.range.2)
  have hv : w ≤ δ*l := hu.trans (mul_le_mul_of_nonneg_left hh₁ q.thin.le)
  have he : exp 1 ≤ l/w := by
    rw [le_div_iff₀ hw]
    refine (mul_le_mul exp_one_lt_three.le hv hw.le (by norm_num)).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left hp.le (by linarith only [q.shrink,q.ratio.2])
  have hh : 1 ≤ log (l/w) := by
    simpa only [log_exp] using log_le_log (exp_pos _) he
  let s := log (l/w) ^ (1/16:ℝ)
  have hs : 1 ≤ s := one_le_rpow hh (by norm_num)
  have hs' : s^16 = log (l/w) := by
    unfold s
    rw [← rpow_mul_natCast (zero_le_one.trans hh)]
    norm_num
  have ht : exp (-(s^16)) = w/l := by
    rw [hs',exp_neg,exp_log (by positivity),inv_div]
  refine ⟨s,⟨hl,hs,?_⟩,?_⟩
  · rw [ht,div_le_iff₀ hp, mul_assoc,← sq]
    exact hu
  rw [width,ht,mul_div_cancel₀ _ hp.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Hinge
end
