module

public import ONModel3D.StatisticalMechanics.Cylinder.Hellinger.Test
import Mathlib.Tactic

/-! Bounded reciprocal tests reduce the upper bound for an affinity to
two tests of square laws. Their model cost is linear in the regularizer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Hellinger

open Filter MeasureTheory Real
open scoped Topology BoundedContinuousFunction

variable {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] {ν : Measure Y}
  {a b a' b' : Y → ℝ} {K M : ℝ}

variable {τ : ℝ}

theorem ratio_upper {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hτ : 0 < τ) :
    (t + τ*s) / (s + τ*t) ≤ τ + τ⁻¹ := by
  rw [div_le_iff₀ (by positivity : 0 < s + τ*t), add_mul]
  calc
    _ = τ*s + τ⁻¹*(τ*t) := by rw [inv_mul_cancel_left₀ hτ.ne', add_comm]
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hτ.le)
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hs.le) (by positivity))

theorem ratio_square {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hτ : 0 < τ) :
    (t + τ*s) / (s + τ*t) * s^2 ≤ s*t + τ*s^2 := by
  calc
    _ ≤ (t + τ*s) / s * s^2 :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity) hs (le_add_of_nonneg_right (by positivity)))
        (sq_nonneg _)
    _ = _ := by field_simp

theorem weighted_pair {r : ℝ} (hr : 0 < r) (x y : ℝ) :
    2 * (x*y) ≤ r * x^2 + r⁻¹ * y^2 := by
  field_simp
  nlinarith only [sq_nonneg (r*x-y)]

namespace Density

variable (h : Density ν a b K) (h' : Density ν a' b' K) (hτ : 0 < τ)

def ratio : Y →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun y => (b' y + τ*b y) / (b y + τ*b' y))
    ((h'.cb.add (continuous_const.mul h.cb)).div (h.cb.add (continuous_const.mul h'.cb))
      (fun y => (add_pos (h.pb _) (mul_pos hτ (h'.pb _))).ne')) (τ + τ⁻¹) fun y => by
        rw [Real.norm_eq_abs, abs_of_pos (div_pos (add_pos (h'.pb _) (mul_pos hτ (h.pb _)))
          (add_pos (h.pb _) (mul_pos hτ (h'.pb _))))]
        exact ratio_upper (h.pb _) (h'.pb _) hτ

theorem ratio_apply (y : Y) : h.ratio h' hτ y = (b' y + τ*b y) / (b y + τ*b' y) := rfl

theorem pair_le (y : Y) (x z : ℝ) :
    2 * (x*z) ≤ h.ratio h' hτ y * x^2 + h'.ratio h hτ y * z^2 := by
  rw [ratio_apply, ratio_apply, ← inv_div (b' y + τ*b y)]
  exact weighted_pair (div_pos (add_pos (h'.pb _) (mul_pos hτ (h.pb _)))
    (add_pos (h.pb _) (mul_pos hτ (h'.pb _)))) _ _

theorem model_le (y : Y) : h.ratio h' hτ y * b y ^ 2 ≤ b y * b' y + τ * b y ^ 2 :=
  ratio_square (h.pb _) (h'.pb _) hτ

end Density

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Hellinger
end
