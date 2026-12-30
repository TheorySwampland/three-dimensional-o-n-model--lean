module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Growth
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A smooth unit of the field as a function of the logarithmic length.
It is the exponential mean of the axial two-point function over one
unit of logarithmic length on each side. Its logarithmic derivatives
of every positive order are bounded uniformly in the length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile

open NonGaussian MeasureTheory Filter Set Real
open NonGaussian.Threshold (axial)
open scoped Topology Convolution ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {f : ℝ → ℝ} {C t l : ℝ}

def window : ContDiffBump (0:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩

/-- An even probability density on the interval from minus one to one. -/
def bump : ℝ → ℝ := window.normed volume

def width (t : ℝ) : ℕ := ⌈exp t⌉₊

/-- Logarithm of one component of the two-point function at length exp t. -/
def level (ν : ProbabilityMeasure (SpinConfiguration 2)) (t : ℝ) : ℝ :=
  log (axial ν (width t) / 2)

def smooth (ν : ProbabilityMeasure (SpinConfiguration 2)) (f : ℝ → ℝ) : ℝ → ℝ :=
  f ⋆[ContinuousLinearMap.mul ℝ ℝ] level ν

def amp (ν : ProbabilityMeasure (SpinConfiguration 2)) (t : ℝ) : ℝ := exp (smooth ν bump t / 2)

theorem amp_pos (ν : ProbabilityMeasure (SpinConfiguration 2)) (t : ℝ) : 0 < amp ν t := exp_pos _

theorem width_pos (t : ℝ) : 0 < width t := Nat.ceil_pos.mpr (exp_pos t)

theorem width_mono : Monotone width := fun _ _ h => Nat.ceil_mono (exp_le_exp.mpr h)

theorem width_ratio (t : ℝ) (hl : 0 ≤ l) : (width (t+l) : ℝ) / width t ≤ 2 * exp l := by
  have hr : (1:ℝ) ≤ width t := by exact_mod_cast width_pos t
  have he : 1 ≤ exp l := one_le_exp hl
  rw [div_le_iff₀ (zero_lt_one.trans_le hr)]
  have h₁ : (width (t+l) : ℝ) ≤ exp (t+l) + 1 := (Nat.ceil_lt_add_one (exp_pos _).le).le
  have h₂ : exp t ≤ width t := Nat.le_ceil _
  have h₃ : 1 ≤ exp l * width t := one_le_mul_of_one_le_of_one_le he hr
  rw [exp_add,mul_comm] at h₁
  linarith only [h₁,h₃,mul_le_mul_of_nonneg_left h₂ (exp_pos l).le]

/-- The level moves by a bounded amount plus three halves of the change of length. -/
theorem level_step (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ t l : ℝ, 0 ≤ l →
      -C ≤ level ν t - level ν (t+l) ∧ level ν t - level ν (t+l) ≤ C + 3/2*l := by
  obtain ⟨η,hg⟩ := Rigid.Growth.of_twist hν Current.bounded_twist
  obtain ⟨c,D,hc,hD,h⟩ := hg.powers
  have hpos (r : ℕ) (hr : 1 ≤ r) : 0 < axial ν r := by
    obtain ⟨a,ha,he⟩ := hg.anchor
    exact (mul_pos ha (div_pos (Threshold.boxSum_pos hν r) (by positivity))).trans_le (he r hr)
  refine ⟨|log c| + |log D| + 3/2*log 2 + 1,by positivity,fun t l hl => ?_⟩
  have hr : 1 ≤ width t := width_pos t
  have hR : width t ≤ width (t+l) := width_mono (le_add_of_nonneg_right hl)
  have hx := hpos _ hr
  have hy := hpos _ (hr.trans hR)
  have hr' : (0:ℝ) < width t := by exact_mod_cast width_pos t
  have hq : 1 ≤ (width (t+l) : ℝ) / width t := by
    rw [one_le_div hr']
    exact_mod_cast hR
  obtain ⟨h₁,h₂⟩ := h _ _ hr hR
  have hs : level ν t - level ν (t+l) = log (axial ν (width t)) - log (axial ν (width (t+l))) := by
    rw [level,level,log_div hx.ne' two_ne_zero,log_div hy.ne' two_ne_zero]
    ring
  rw [hs]
  have h2 := log_nonneg (one_le_two (α := ℝ))
  constructor
  · have h₃ : c * axial ν (width (t+l)) ≤ axial ν (width t) := by
      refine le_trans ?_ h₁
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hy.le
        (one_le_rpow hq (by linarith only [hg.gap]))) hc.le
    have h₄ := log_le_log (by positivity) h₃
    rw [log_mul hc.ne' hy.ne'] at h₄
    linarith only [h₄,neg_abs_le (log c),abs_nonneg (log D),h2]
  · have h₃ : axial ν (width t) ≤ D * (2*exp l)^(3/2:ℝ) * axial ν (width (t+l)) := by
      refine h₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hD.le) hy.le)
      exact (rpow_le_rpow_of_exponent_le hq (by linarith only [hg.gap])).trans
        (rpow_le_rpow (zero_le_one.trans hq) (width_ratio t hl) (by norm_num))
    have h₄ := log_le_log hx h₃
    rw [log_mul (by positivity) hy.ne',log_mul hD.ne' (by positivity),
      log_rpow (by positivity),log_mul two_ne_zero (exp_pos l).ne',log_exp] at h₄
    linarith only [h₄,le_abs_self (log D),abs_nonneg (log c)]

theorem level_near (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ t v : ℝ, |level ν (t+v) - level ν t| ≤ C + 3/2*|v| := by
  obtain ⟨C,hC,h⟩ := level_step hν
  refine ⟨C,hC,fun t v => ?_⟩
  rcases le_total 0 v with hv | hv
  · obtain ⟨h₁,h₂⟩ := h t v hv
    rw [abs_of_nonneg hv]
    exact abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₁,hv]⟩
  · obtain ⟨h₁,h₂⟩ := h (t+v) (-v) (neg_nonneg.mpr hv)
    rw [add_neg_cancel_right] at h₁ h₂
    rw [abs_of_nonpos hv]
    exact abs_le.mpr ⟨by linarith only [h₁,hv],by linarith only [h₂]⟩

theorem measurable_level (ν : ProbabilityMeasure (SpinConfiguration 2)) : Measurable (level ν) :=
  measurable_log.comp (((measurable_from_nat (f := axial ν)).comp
    (Nat.measurable_ceil.comp measurable_exp)).div_const 2)

theorem integrable_level (hν : IsFreeBoundaryState betaChi ν) : LocallyIntegrable (level ν) := by
  obtain ⟨C,_,h⟩ := level_near hν
  have hc : Continuous fun v : ℝ => C + 3/2*|v| + |level ν 0| := by fun_prop
  refine hc.locallyIntegrable.mono (measurable_level ν).aestronglyMeasurable
    (.of_forall fun v => ?_)
  have hv := h 0 v
  rw [zero_add] at hv
  rw [Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  have ht := abs_add_le (level ν v - level ν 0) (level ν 0)
  rw [sub_add_cancel] at ht
  exact ht.trans (add_le_add hv le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile
end
