module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Decay
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity

/-! Exponential reweighting of the time spent on a word can be
absorbed by a nonnegative sum of marked kernels. This preserves
the ability to interchange that kernel with an ordinary bridge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection

open MeasureTheory NonGaussian
open NonGaussian.Bridge.Chain NonGaussian.Bridge.Chain.Marks
open scoped ENNReal Classical

variable {I : Type} [Fintype I] {v : I → ℝ} {F : Reading I} {p q : I → ℝ}

def amount (v p : I → ℝ) := ∑ x, v x * p x

def tilt (v : I → ℝ) (F : Reading I) : Reading I :=
  fun p => ENNReal.ofReal (Real.exp (amount v p)) * F p

theorem measurable_tilt (v : I → ℝ) (hF : Measurable F) : Measurable (tilt v F) := by
  have hm : Measurable (amount v) := by unfold amount; fun_prop
  exact hm.exp.ennreal_ofReal.mul hF

theorem amount_sub (v p q : I → ℝ) : amount v p - amount v q = ∑ x, v x * (p x-q x) := by
  simp only [amount,Finset.sum_sub_distrib,mul_sub]

theorem amount_mono (hv : 0 ≤ v) (h : q ≤ p) : amount v q ≤ amount v p :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hv x)

private theorem series {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal (Real.exp t) =
      ∑' n : ℕ, (n.factorial : ℝ≥0∞)⁻¹ * ENNReal.ofReal t ^ n := by
  have hs : HasSum (fun n : ℕ => t^n / (n.factorial : ℝ)) (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp t
  rw [← hs.tsum_eq,ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs.summable]
  refine tsum_congr fun n => ?_
  rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_pow ht,
    ENNReal.ofReal_natCast,ENNReal.div_eq_inv_mul]

theorem lag_series (hv : 0 ≤ v) (h : q ≤ p) (F : Reading I) :
    ENNReal.ofReal (Real.exp (amount v p)) * F q =
      ∑' n : ℕ, (n.factorial : ℝ≥0∞)⁻¹ *
        (lag (fun i => ENNReal.ofReal (v i)) p q ^ n * tilt v F q) := by
  have he : ENNReal.ofReal (Real.exp (amount v p - amount v q) * Real.exp (amount v q)) =
      ENNReal.ofReal (Real.exp (amount v p - amount v q)) * ENNReal.ofReal (Real.exp (amount v q)) :=
    ENNReal.ofReal_mul (Real.exp_pos _).le
  rw [← Real.exp_add,sub_add_cancel,series (sub_nonneg.mpr (amount_mono hv h))] at he
  simp only [tilt,he,Long.Cone.Full.lag_one hv h,← amount_sub,
    ← ENNReal.tsum_mul_right,mul_assoc]

variable [DecidableEq I]

omit [Fintype I] in
theorem act_series {α : Type} [Countable α] (a : Kernel I) {f : α → Reading I}
    (hf : ∀ n, Measurable (f n)) (q : I → ℝ) :
    act a (fun p => ∑' n, f n p) q = ∑' n, act a (f n) q := by
  simp only [act,integrate_sum _ hf,← ENNReal.tsum_mul_left]
  exact tsum_comm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection
end
