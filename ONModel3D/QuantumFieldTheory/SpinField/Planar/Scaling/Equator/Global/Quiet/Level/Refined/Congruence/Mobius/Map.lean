module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-! A fractional linear map with small real parameters and no pole on the working disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence.Mobius

open Metric Real Set
open scoped ComplexConjugate Topology Pointwise

variable {a b k r s t θ α : ℝ} {z w c d : ℂ}


def map (a b : ℝ) (z : ℂ) := (z + a) / (1 - b*z)

structure Small (a b : ℝ) : Prop where
  offset_le : |a| ≤ 1/1000
  slope : |b| ≤ 1/1000

namespace Small

variable (h : Small a b)
include h

theorem neg : Small (-a) (-b) := ⟨by rw [abs_neg]; exact h.offset_le,by rw [abs_neg]; exact h.slope⟩

theorem factor : 99/100 ≤ 1 + a*b ∧ 1 + a*b ≤ 101/100 := by
  have hs : |a*b| ≤ 1/1000 * (1/1000) := by
    rw [abs_mul]
    exact mul_le_mul h.offset_le h.slope (abs_nonneg _) (by norm_num)
  constructor <;> linarith only [abs_le.mp hs]

theorem pos : 0 < 1 + a*b := lt_of_lt_of_le (by norm_num) h.factor.1

theorem denominator (hz : ‖z‖ ≤ 6) :
    99/100 ≤ ‖1 - (b : ℂ)*z‖ ∧ ‖1 - (b : ℂ)*z‖ ≤ 101/100 := by
  have he : ‖(b : ℂ)*z‖ ≤ 1/1000*6 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul h.slope hz (norm_nonneg _) (by norm_num)
  have hl := norm_sub_norm_le (1:ℂ) (b*z)
  have hr := norm_sub_le (1:ℂ) (b*z)
  rw [norm_one] at hl hr
  constructor <;> linarith only [he,hl,hr]

theorem regular (hz : ‖z‖ ≤ 6) : 1-(b : ℂ)*z ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (h.denominator hz).1)

theorem norm_le (hz : ‖z‖ ≤ 5) : ‖map a b z‖ ≤ ‖z‖ + 1/10 := by
  have hw := h.denominator (hz.trans (by norm_num))
  rw [map,norm_div,div_le_iff₀ (lt_of_lt_of_le (by norm_num) hw.1)]
  refine (norm_add_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left hw.1 (by positivity : 0 ≤ ‖z‖ + 1/10)))
  rw [Complex.norm_real,Real.norm_eq_abs]
  linarith only [hz,h.offset_le]

theorem continuous (hz : ‖z‖ ≤ 6) : ContinuousAt (map a b) z :=
  (continuousAt_id.add continuousAt_const).div
    (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) (h.regular hz)

theorem product (hz : ‖z‖ ≤ 6) : map a b z * (1 - (b:ℂ)*z) = z + a :=
  div_mul_cancel₀ _ (h.regular hz)

theorem undo (hz : ‖z‖ ≤ 5) : map (-a) (-b) (map a b z) = z := by
  have h₁ := h.product (hz.trans (by norm_num))
  have h₂ := h.neg.regular ((h.norm_le hz).trans (by linarith only [hz]))
  rw [map,div_eq_iff h₂,Complex.ofReal_neg,Complex.ofReal_neg]
  linear_combination h₁

theorem ratio (hz : ‖z‖ ≤ 6) (hw : ‖w‖ ≤ 6) :
    dist (map a b z) (map a b w) * (‖1-(b:ℂ)*z‖ * ‖1-(b:ℂ)*w‖) = (1+a*b)*dist z w := by
  have he : (map a b z-map a b w)*((1-(b:ℂ)*z)*(1-(b:ℂ)*w)) =
      ((1+a*b:ℝ):ℂ)*(z-w) := by
    rw [Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_mul]
    linear_combination (1-(b:ℂ)*w)*h.product hz - (1-(b:ℂ)*z)*h.product hw
  rw [dist_eq_norm,dist_eq_norm,← norm_mul,← norm_mul,he,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg h.pos.le]

theorem distortion (hz : ‖z‖ ≤ 6) (hw : ‖w‖ ≤ 6) :
    dist (map a b z) (map a b w) ≤ 11/10 * dist z w ∧
    dist z w ≤ 11/10 * dist (map a b z) (map a b w) := by
  have hl := mul_le_mul (h.denominator hz).1 (h.denominator hw).1
    (by norm_num) (norm_nonneg _)
  have hu := mul_le_mul (h.denominator hz).2 (h.denominator hw).2
    (norm_nonneg _) (by norm_num)
  have hs := mul_le_mul_of_nonneg_left hl (dist_nonneg (x := map a b z) (y := map a b w))
  have ht := mul_le_mul_of_nonneg_left hu (dist_nonneg (x := map a b z) (y := map a b w))
  rw [h.ratio hz hw] at hs ht
  constructor <;> linarith only [hs,ht,mul_le_mul_of_nonneg_right h.factor.1
    (dist_nonneg (x := z) (y := w)),mul_le_mul_of_nonneg_right h.factor.2
      (dist_nonneg (x := z) (y := w)),dist_nonneg (x := z) (y := w)]

end Small

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence.Mobius
end
