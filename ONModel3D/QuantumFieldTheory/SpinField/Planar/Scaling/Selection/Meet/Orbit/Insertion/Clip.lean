module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Projection
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Holder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Truncate only the near test. A fourth-moment price in the
discarded part lets us choose an exponentially large threshold,
independently of the size of the input alphabet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion

open Filter MeasureTheory
open scoped ENNReal

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
    {F G : Ω → ℝ} {T δ : ℝ}

def cut (T x : ℝ) := if |x| ≤ T then x else 0

theorem cut_le (hT : 0 < T) (x : ℝ) : |cut T x| ≤ T := by
  unfold cut
  split
  · assumption
  rw [abs_zero]
  exact hT.le

theorem cut_integrable (hf : Measurable F) [IsProbabilityMeasure μ] (hT : 0 < T) :
    MemLp (cut T ∘ F) 2 μ := by
  have hm : Measurable (cut T ∘ F) :=
    Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hf) measurable_const)
      hf measurable_const
  exact MemLp.of_bound hm.aestronglyMeasurable T (.of_forall fun x =>
    (Real.norm_eq_abs _).trans_le (cut_le hT _))

theorem cut_loss (hf : MemLp F 4 μ) (hT : 0 < T) :
    lpNorm (F - cut T ∘ F) 2 μ ≤ T⁻¹ * lpNorm F 4 μ ^ 2 := by
  have : ENNReal.HolderTriple 4 4 2 := by
    exact_mod_cast Reference.LocalTest.doubled 2
  have h₂ : MemLp (F * F) 2 μ := hf.mul hf
  have hu := h₂.const_smul T⁻¹
  have hp (x : Ω) : ‖(F - cut T ∘ F) x‖ ≤ (T⁻¹ • (F*F)) x := by
    rw [Pi.sub_apply,Function.comp_apply,Real.norm_eq_abs,Pi.smul_apply,smul_eq_mul,
      Pi.mul_apply,← sq]
    rcases le_or_gt |F x| T with h|h
    · rw [cut,ite_eq_left h,sub_self,abs_zero]
      positivity
    rw [cut,ite_eq_right h.not_ge,sub_zero,le_inv_mul_iff₀ hT,← sq_abs,sq]
    exact mul_le_mul_of_nonneg_right h.le (abs_nonneg _)
  refine (lpNorm_mono_real hu hp).trans ?_
  rw [lpNorm_const_smul,show (‖T⁻¹‖₊:ℝ) = T⁻¹ from Real.norm_of_nonneg (by positivity),sq]
  exact mul_le_mul_of_nonneg_left (moment_holder hf hf) (by positivity)

variable [IsProbabilityMeasure μ] {u w : MeasurableSpace Ω}

theorem difference (hf : MemLp F 2 μ) (hg : MemLp G 2 μ) (u : MeasurableSpace Ω) :
    lpNorm (μ[F | u] - μ[G | u]) 2 μ ≤ lpNorm (F-G) 2 μ := by
  rw [← moment_congr (condExp_sub (hf.integrable (by norm_num)) (hg.integrable (by norm_num)) u)]
  exact moment_condExp (hf.sub hg) (by norm_num) u

omit [IsProbabilityMeasure μ] in
theorem second_le (hf : MemLp F 2 μ) (hd : 0 ≤ δ)
    (h : (∫ x, |F x|^2 ∂μ) ≤ δ^2) :
    lpNorm F 2 μ ≤ δ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  simpa [Real.sqrt_eq_rpow] using
    (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hd)

theorem cut_projection (hf : MemLp F 4 μ) (hm : Measurable[m] F)
    (hT : 0 < T) (hd : 0 ≤ δ)
    (h : (∫ x, |(μ[cut T ∘ F | w]) x - (μ[cut T ∘ F | u]) x|^2 ∂μ) ≤ δ^2) :
    lpNorm (μ[F | w] - μ[F | u]) 2 μ ≤ δ + 2 * (T⁻¹ * lpNorm F 4 μ ^ 2) := by
  have h₂ : MemLp F 2 μ := hf.mono_exponent (by norm_num)
  have hg := cut_integrable (μ := μ) hm hT
  have h₁ := (difference h₂ hg w).trans (cut_loss hf hT)
  have h₃ := (difference h₂ hg u).trans (cut_loss hf hT)
  rw [lpNorm_sub_comm] at h₃
  have hb := second_le ((hg.condExp (m := w) (by norm_num)).sub
    (hg.condExp (m := u) (by norm_num))) hd h
  refine (lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub (h₂.condExp (by norm_num))
    (hg.condExp (m := w) (by norm_num)) (by norm_num)).trans ?_
  have hu := lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub
    (hg.condExp (m := w) (by norm_num)) (hg.condExp (m := u) (by norm_num))
    (h := μ[F | u]) (by norm_num)
  linarith only [h₁,h₃,hb,hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion
end
