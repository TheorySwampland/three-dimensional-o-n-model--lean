module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith

/-! Signal truncation in longitudinal-zero/sparse.md, lines 62–72.
The L¹ cost is controlled by the two second moments, uniformly over
all measurable tests bounded in absolute value by one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open MeasureTheory

def truncate (M b r : ℝ) : ℝ :=
  if r ≤ M then max (-M) (min M b) else 0

variable {M : ℝ}

theorem abs_truncate_le (hM : 0 < M) (b r : ℝ) : |truncate M b r| ≤ M := by
  unfold truncate
  split
  · exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · exact (abs_zero.le.trans hM.le)

theorem le_of_truncate_ne_zero {b r : ℝ} (h : truncate M b r ≠ 0) : r ≤ M := by
  by_contra hn
  exact h (ite_eq_right hn)

theorem truncate_eq_self {b r : ℝ} (hb : |b| ≤ M) (hr : r ≤ M) : truncate M b r = b := by
  rw [truncate, ite_eq_left hr, min_eq_right (abs_le.mp hb).2, max_eq_right (abs_le.mp hb).1]

theorem mul_abs_sub_truncate_le (hM : 0 < M) (b r : ℝ) :
    M * |b - truncate M b r| ≤ 2 * b^2 + r^2 := by
  by_cases hb : |b| ≤ M
  · by_cases hr : r ≤ M
    · rw [truncate_eq_self hb hr, sub_self, abs_zero, mul_zero]
      positivity
    · rw [truncate, ite_eq_right hr, sub_zero]
      refine (mul_le_mul_of_nonneg_left hb hM.le).trans ?_
      rw [← sq]
      exact (pow_le_pow_left₀ hM.le (le_of_not_ge hr) 2).trans
        (le_add_of_nonneg_left (by positivity))
  · have h := le_of_not_ge hb
    calc
      _ ≤ |b| * (|b| + |b|) :=
        mul_le_mul h ((abs_sub _ _).trans
          (add_le_add le_rfl ((abs_truncate_le hM b r).trans h))) (abs_nonneg _) (abs_nonneg _)
      _ = 2 * b^2 := by rw [mul_add, ← sq, sq_abs, two_mul]
      _ ≤ _ := le_add_of_nonneg_right (sq_nonneg _)

variable {Ω : Type*} [MeasurableSpace Ω] {B r h : Ω → ℝ}

theorem measurable_truncate (M : ℝ) (hB : Measurable B) (hr : Measurable r) :
    Measurable (fun x => truncate M (B x) (r x)) :=
  Measurable.ite (measurableSet_le hr measurable_const)
    (measurable_const.max (measurable_const.min hB)) measurable_const

theorem measurable_truncate_of_continuous [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
    (M : ℝ) (hB : Continuous B) (hr : Continuous r) :
    Measurable (fun x => truncate M (B x) (r x)) :=
  measurable_truncate M hB.measurable hr.measurable

variable (μ : Measure Ω) [IsFiniteMeasure μ]

theorem integrable_truncate (hM : 0 < M) (hB : Measurable B) (hr : Measurable r) :
    Integrable (fun x => truncate M (B x) (r x)) μ :=
  Integrable.of_bound (measurable_truncate M hB hr).aestronglyMeasurable M
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (abs_truncate_le hM (B x) (r x)))

theorem integrable_truncate_of_continuous [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
    (hM : 0 < M) (hB : Continuous B) (hr : Continuous r) :
    Integrable (fun x => truncate M (B x) (r x)) μ :=
  integrable_truncate μ hM hB.measurable hr.measurable

theorem integrable_signal_mul (hB : Measurable B) (hB₂ : Integrable (fun x => B x ^ 2) μ)
    (hh : Measurable h) (h1 : ∀ x, |h x| ≤ 1) : Integrable (fun x => B x * h x) μ :=
  (((memLp_two_iff_integrable_sq hB.aestronglyMeasurable).mpr hB₂).integrable
    (by norm_num)).mul_bdd hh.aestronglyMeasurable
      (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (h1 x))

theorem integrable_truncate_mul (hM : 0 < M) (hB : Measurable B) (hr : Measurable r)
    (hh : Measurable h) (h1 : ∀ x, |h x| ≤ 1) :
    Integrable (fun x => truncate M (B x) (r x) * h x) μ :=
  (integrable_truncate μ hM hB hr).mul_bdd hh.aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (h1 x))

theorem integral_abs_sub_truncate_le (hM : 0 < M) (hB : Measurable B) (hr : Measurable r)
    (hB₂ : Integrable (fun x => B x ^ 2) μ) (hr₂ : Integrable (fun x => r x ^ 2) μ) :
    (∫ x, |B x - truncate M (B x) (r x)| ∂μ) ≤
      (2 * (∫ x, B x ^ 2 ∂μ) + ∫ x, r x ^ 2 ∂μ) / M := by
  have hi := ((memLp_two_iff_integrable_sq hB.aestronglyMeasurable).mpr hB₂).integrable
    (by norm_num)
  have hd := (hi.sub (integrable_truncate μ hM hB hr)).abs
  rw [le_div_iff₀ hM, mul_comm, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hB₂.const_mul 2) hr₂]
  exact integral_mono (hd.const_mul _) ((hB₂.const_mul _).add hr₂)
    fun x => mul_abs_sub_truncate_le hM _ _

theorem abs_integral_sub_truncate_mul_le (hM : 0 < M) (hB : Measurable B) (hr : Measurable r)
    (hB₂ : Integrable (fun x => B x ^ 2) μ) (hr₂ : Integrable (fun x => r x ^ 2) μ)
    (hh : Measurable h) (h1 : ∀ x, |h x| ≤ 1) :
    |(∫ x, B x * h x ∂μ) - (∫ x, truncate M (B x) (r x) * h x ∂μ)| ≤
      (2 * (∫ x, B x ^ 2 ∂μ) + ∫ x, r x ^ 2 ∂μ) / M := by
  have hi := ((memLp_two_iff_integrable_sq hB.aestronglyMeasurable).mpr hB₂).integrable
    (by norm_num)
  have hd := (hi.sub (integrable_truncate μ hM hB hr)).abs
  rw [← integral_sub (integrable_signal_mul μ hB hB₂ hh h1)
    (integrable_truncate_mul μ hM hB hr hh h1), ← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_of_norm_le hd (ae_of_all _ fun x => ?_))
    (integral_abs_sub_truncate_le μ hM hB hr hB₂ hr₂)
  rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (h1 x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
