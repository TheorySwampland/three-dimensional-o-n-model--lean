module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Recovery.Scale.Window
import Mathlib.Tactic.Linarith

/-! # The cost of a time test inside a larger window -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Recovery

open Filter MeasureTheory
open scoped Topology
open UniqueCFT.Selection UniqueCFT.Selection.Loop Set

theorem test_bound {α τ a b A C K : ℝ} {f φ : ℝ → ℝ}
    (ha : 0 < α) (hτ : τ ∈ Ioc (0:ℝ) 1) (hab : a ≤ b)
    (hA : -(A+1) ≤ a) (hB : b ≤ A+1) (hf : Measurable f)
    (hc : ∃ g, Continuous g ∧ ∀ x : ℝ, |f x| ≤ g x)
    (hw : ∀ x, Weighted α f x) (hφ : TimeTest φ)
    (hC : 0 < C) (hψ : ∀ s ∈ Icc (-1:ℝ) 1, |correctedTest (α*τ) φ s| ≤ C/τ^2)
    (_hK : 0 ≤ K) (hg : (∫ x in -(A+2)..A+2, |smooth α f x|) ≤ K) :
    |(∫ s in (-1:ℝ)..1, φ s * ∫ x in a..b, f (x+τ*s))| ≤ 2*(C/τ^2)*K := by
  have h₁ : (-1:ℝ) ≤ 1 := by norm_num
  rw [(interval_test ha hτ.1 hab hf hc hw hφ).2.2,intervalIntegral.integral_of_le h₁,
    ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := C/τ^2*K) measure_Ioc_lt_top ?_).trans_eq ?_
  · intro s hs
    have hu := Ioc_subset_Icc_self hs
    rw [Real.norm_eq_abs,abs_mul,intervalIntegral.integral_comp_add_right]
    refine mul_le_mul (hψ s hu) ?_ (abs_nonneg _) (div_nonneg hC.le (sq_nonneg τ))
    have hl : -(A+2) ≤ a+τ*s := by
      linarith only [hA,hτ.2,mul_le_mul_of_nonneg_left hu.1 hτ.1.le]
    have hr : b+τ*s ≤ A+2 := by
      linarith only [hB,hτ.2,mul_le_mul_of_nonneg_left hu.2 hτ.1.le]
    have hv := add_le_add_left hab (τ*s)
    have hm := intervalIntegral.integral_mono_interval (μ := volume) hl hv hr
      (.of_forall fun x => abs_nonneg _) ((continuous_smooth ha hf (hw 0)).abs.intervalIntegrable _ _)
    apply le_trans _ (hm.trans hg)
    rw [intervalIntegral.integral_of_le hv,intervalIntegral.integral_of_le hv,← Real.norm_eq_abs]
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (μ := volume.restrict (Ioc (a+τ*s) (b+τ*s))) (smooth α f)
  rw [Real.volume_real_Ioc_of_le h₁]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Recovery
end
