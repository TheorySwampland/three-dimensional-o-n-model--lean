module

public import ONModel3D.StatisticalMechanics.Cylinder.Hellinger.Test
import Mathlib.Tactic

/-! Clip the model ratio of amplitudes. Its squared truncation error is
bounded by the fourth-moment budget divided by the square of the cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Hellinger

open Filter MeasureTheory Real
open scoped Topology BoundedContinuousFunction

variable {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] {ν : Measure Y}
  {a b a' b' : Y → ℝ} {K M : ℝ}

theorem clip_error {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hM : 1 ≤ M) :
    (x - min M (x / y) * y)^2 ≤ (M^2)⁻¹ * (x ^ 4 / y ^ 2) := by
  have hm : 0 < M := one_pos.trans_le hM
  rcases le_total (x/y) M with h | h
  · rw [min_eq_right h, div_mul_cancel₀ _ hy.ne', sub_self, zero_pow (by norm_num : 2 ≠ 0)]
    positivity
  rw [min_eq_left h]
  have h₁ := (le_div_iff₀ hy).mp h
  have h₂ : (x - M*y)^2 ≤ x^2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr h₁) (sub_le_self _ (by positivity)) _
  refine h₂.trans ?_
  rw [le_inv_mul_iff₀ (sq_pos_of_pos hm), le_div_iff₀ (sq_pos_of_pos hy)]
  calc
    _ = x^2 * (M*y)^2 := by ring
    _ ≤ x^2 * x^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ _) (sq_nonneg _)
    _ = _ := by ring

namespace Density

def cut (h : Density ν a b K) (hM : 1 ≤ M) : Y →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun y => min M (a y / b y))
    (continuous_const.min (h.ca.div h.cb (fun y => (h.pb y).ne'))) M fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (le_min (zero_le_one.trans hM) (div_nonneg (h.pa y).le (h.pb y).le))]
      exact min_le_left _ _

variable (h : Density ν a b K) (hM : 1 ≤ M)

theorem cut_nonneg (y : Y) : 0 ≤ h.cut hM y :=
  le_min (zero_le_one.trans hM) (div_nonneg (h.pa y).le (h.pb y).le)

theorem cut_le (y : Y) : h.cut hM y ≤ M := min_le_left _ _

theorem cut_mul_le (y : Y) : h.cut hM y * b y ≤ a y :=
  (le_div_iff₀ (h.pb y)).mp (min_le_right _ _)

variable [OpensMeasurableSpace Y]

theorem cut_mem : MemLp (fun y => h.cut hM y * b y) 2 ν :=
  test_mem _ measurable_id h.mem_b

theorem cut_square : (∫ y, (h.cut hM y * b y)^2 ∂ν) ≤ 1 := by
  refine (integral_mono (h.cut_mem hM).integrable_sq h.mem_a.integrable_sq ?_).trans_eq h.na
  exact fun y => pow_le_pow_left₀ (mul_nonneg (h.cut_nonneg hM y) (h.pb y).le)
    (h.cut_mul_le hM y) _

theorem cut_mixed : (∫ y, h.cut hM y * (a y * b y) ∂ν) ≤ 1 := by
  have hi : Integrable (fun y => h.cut hM y * (a y * b y)) ν :=
    test_int _ measurable_id (pair_int h.mem_a h.mem_b)
  refine (integral_mono hi h.mem_a.integrable_sq ?_).trans_eq h.na
  intro y
  dsimp only
  rw [mul_left_comm, sq]
  exact mul_le_mul_of_nonneg_left (h.cut_mul_le hM y) (h.pa y).le

theorem cut_error : (∫ y, (a y - h.cut hM y * b y)^2 ∂ν) ≤ K / M^2 := by
  have hi : Integrable (fun y => (a y - h.cut hM y * b y)^2) ν :=
    (h.mem_a.sub (h.cut_mem hM)).integrable_sq
  refine (integral_mono hi (h.fourth.const_mul (M^2)⁻¹)
    (fun y => clip_error (h.pa y) (h.pb y) hM)).trans ?_
  rw [integral_const_mul, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left h.bound (inv_nonneg.mpr (sq_nonneg _))

end Density

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Hellinger
end
