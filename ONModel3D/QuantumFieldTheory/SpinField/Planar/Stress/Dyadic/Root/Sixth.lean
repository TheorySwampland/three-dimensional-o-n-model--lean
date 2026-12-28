module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Mean
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.Convex.Integral

/-! Averaging over Palm plans contracts the joint sixth moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory


variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Ω → Observable}

private theorem sixth_mean {f : Ω → ℝ} (hi : Integrable f μ)
    (hp : Integrable (fun ω => ‖f ω‖ ^ 6) μ) :
    ‖∫ ω, f ω ∂μ‖ ^ 6 ≤ ∫ ω, ‖f ω‖ ^ 6 ∂μ := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm f) 6).trans ?_
  exact (convexOn_pow (𝕜 := ℝ) 6).map_integral_le
    (continuous_pow 6).continuousOn isClosed_Ici
    (.of_forall fun _ => norm_nonneg _) hi.norm hp

theorem mean_sixth
    (hF : Measurable (fun p : Ω × SpinConfiguration 2 => F p.1 p.2))
    (hL : MemLp (fun p : Ω × SpinConfiguration 2 => F p.1 p.2) 6 (μ.prod ν.toMeasure)) :
    MemLp (mean μ F) 6 ν.toMeasure ∧
    lpNorm (mean μ F) 6 ν.toMeasure ≤
      lpNorm (fun p : Ω × SpinConfiguration 2 => F p.1 p.2) 6 (μ.prod ν.toMeasure) := by
  let G (p : Ω × SpinConfiguration 2) := F p.1 p.2
  have hi : Integrable G (μ.prod ν.toMeasure) := hL.integrable (by norm_num)
  have hp : Integrable (fun p => ‖G p‖ ^ 6) (μ.prod ν.toMeasure) := by
    have hh : MemLp G ((6 : ℕ) : ENNReal) (μ.prod ν.toMeasure) := by simpa using hL
    exact hh.integrable_norm_pow'
  have hm : Measurable (mean μ F) := mean_measurable hF
  have hle : ∀ᵐ σ ∂ν.toMeasure, ‖mean μ F σ‖ ^ 6 ≤ ∫ ω, ‖G (ω,σ)‖ ^ 6 ∂μ := by
    filter_upwards [hi.prod_left_ae,hp.prod_left_ae] with σ h₁ h₂
    exact sixth_mean h₁ h₂
  have hμ : Integrable (fun σ => ‖mean μ F σ‖ ^ 6) ν.toMeasure := by
    refine hp.integral_prod_right.mono' (hm.norm.pow_const _).aestronglyMeasurable ?_
    filter_upwards [hle] with σ hσ
    rwa [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ ‖mean μ F σ‖ ^ 6)]
  constructor
  · rw [← integrable_norm_rpow_iff hm.aestronglyMeasurable (by norm_num : (6 : ENNReal) ≠ 0)
      (by norm_num)]
    norm_num
    exact hμ
  · rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hm.aestronglyMeasurable,
      lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hL.aestronglyMeasurable]
    apply Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) _ (by positivity)
    norm_num
    exact (integral_mono_ae hμ hp.integral_prod_right hle).trans_eq
      (integral_prod_symm _ hp).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
