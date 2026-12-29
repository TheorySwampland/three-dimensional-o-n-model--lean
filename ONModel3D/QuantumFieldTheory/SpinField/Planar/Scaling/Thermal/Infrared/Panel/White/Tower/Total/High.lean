module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! One top moment controls all the powers required by the normalized sum,
including the constant term at exponent zero. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower

open MeasureTheory

theorem high {Ω : Type} [MeasurableSpace Ω] {μ : ProbabilityMeasure Ω}
    {p k : ℕ} {B K : ℝ} {F : Ω → ℝ} (hk : k ≤ 2*p) (hB : 0 < B)
    (hf : Measurable F) (hn : ∀ σ, 0 ≤ F σ)
    (hi : Integrable (fun σ => F σ ^ (2*p)) μ.toMeasure)
    (he : (∫ σ, F σ ^ (2*p) ∂μ.toMeasure) ≤ K * B^(2*p)) :
    (∫ σ, (1 + F σ/B)^k ∂μ.toMeasure) ≤ (2:ℝ)^(2*p) * (1+K) := by
  have h₀ (x : ℝ) (hx : 0 ≤ x) :
      (1+x)^k ≤ (2:ℝ)^(2*p) * (1+x^(2*p)) := by
    have ht : 1+x ≤ 2*max 1 x := by linarith only [le_max_left 1 x,le_max_right 1 x]
    refine (pow_le_pow_left₀ (by positivity) ht k).trans ?_
    rw [mul_pow]
    refine mul_le_mul (pow_le_pow_right₀ one_le_two hk) ?_ (by positivity) (by positivity)
    refine (pow_le_pow_right₀ (le_max_left ..) hk).trans ?_
    rcases le_total 1 x with h|h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left zero_le_one
    rw [max_eq_left h,one_pow]
    exact le_add_of_nonneg_right (pow_nonneg hx _)
  let G := fun σ => (2:ℝ)^(2*p) * (1 + F σ^(2*p) / B^(2*p))
  have hG : Integrable G μ.toMeasure :=
    ((integrable_const 1).add (hi.div_const _)).const_mul _
  have hle (σ : Ω) : (1+F σ/B)^k ≤ G σ := by
    rw [show G σ = (2:ℝ)^(2*p) * (1+(F σ/B)^(2*p)) by rw [div_pow]]
    exact h₀ _ (div_nonneg (hn σ) hB.le)
  have hc : Integrable (fun σ => (1+F σ/B)^k) μ.toMeasure := by
    refine hG.mono' ((measurable_const.add (hf.div_const B)).pow_const k).aestronglyMeasurable
      (.of_forall fun σ => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg
      (add_nonneg zero_le_one (div_nonneg (hn σ) hB.le)) _)]
    exact hle σ
  refine (integral_mono hc hG hle).trans ?_
  unfold G
  rw [integral_const_mul,integral_add (integrable_const _) (hi.div_const _),
    integral_const,probReal_univ,one_smul,integral_div]
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl ((div_le_iff₀ (by positivity)).mpr he)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower
end
