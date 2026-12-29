module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Average
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith

/-! A mean logarithmic entropy bound controls the integral
lost on truncating a nonnegative density. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank.Empirical

open MeasureTheory Filter
open Recovery.Block.Compact (compact_integrable)

private theorem mul_log_lower {t : ℝ} (ht : 0 ≤ t) : -1 ≤ t*Real.log t := by
  rcases ht.eq_or_lt with he|hp
  · rw [← he,zero_mul]
    norm_num
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h
  have h' := mul_le_mul_of_nonneg_left h ht
  rw [mul_sub,mul_inv_cancel₀ hp.ne',mul_one,mul_neg] at h'
  linarith only [h',ht]

theorem trim_point {M t : ℝ} (hM : 1 < M) (ht : 0 ≤ t) :
    Real.log M * (t - min t M) ≤ t*Real.log t+1 := by
  rcases le_or_gt t M with h|h
  · rw [min_eq_left h,sub_self,mul_zero]
    linarith only [mul_log_lower ht]
  rw [min_eq_right h.le]
  refine (mul_le_mul_of_nonneg_left (sub_le_self _ (zero_lt_one.trans hM).le)
    (Real.log_pos hM).le).trans ?_
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (Real.log_le_log (zero_lt_one.trans hM) h.le) ht).trans
    (le_add_of_nonneg_right zero_le_one)

theorem trim_entropy {A : Type} [TopologicalSpace A] [CompactSpace A]
    [MeasurableSpace A] [BorelSpace A] (μ : Measure A) [IsFiniteMeasure μ]
    {p f : A → ℝ} (hp : Continuous p) (hf : Continuous f)
    (hpn : ∀ a, 0 ≤ p a) (hfn : ∀ a, 0 ≤ f a)
    (h1 : (∫ a, p a ∂μ) = 1) {C M : ℝ} (hM : 1 < M)
    (hE : (∫ a, p a * (f a*Real.log (f a)) ∂μ) ≤ C) :
    (∫ a, p a * (f a-min (f a) M) ∂μ) ≤ (C+1)/Real.log M := by
  have hleft : Integrable (fun a => p a*(f a-min (f a) M)) μ :=
    compact_integrable (hp.mul (hf.sub (hf.min continuous_const)))
  have hright := compact_integrable (μ := μ) (hp.mul (Real.continuous_mul_log.comp hf))
  have he (a : A) : Real.log M * (p a * (f a-min (f a) M)) ≤
      p a * (f a*Real.log (f a)) + p a := by
    have h := mul_le_mul_of_nonneg_left (trim_point hM (hfn a)) (hpn a)
    nlinarith only [h]
  have hi := integral_mono (hleft.const_mul (Real.log M)) (hright.add (compact_integrable hp)) he
  rw [integral_const_mul,integral_add' hright (compact_integrable hp),h1] at hi
  apply (le_div_iff₀ (Real.log_pos hM)).mpr
  rw [mul_comm]
  exact hi.trans (add_le_add hE le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank.Empirical
end
