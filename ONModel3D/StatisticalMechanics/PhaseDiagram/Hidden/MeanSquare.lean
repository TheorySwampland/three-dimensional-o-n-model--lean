module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.Mean
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith

/-! Second moments of planar averages, embedding/charge-axis.md,
lines 19–22. Centering at the full mean controls both coordinates.
Centering on the real axis only uses the first coordinate. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden

open MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ+} {i j : Fin N} {μ : ProbabilityMeasure (SpinConfiguration N)}
  {A : C(SpinConfiguration N,ℂ)}

private theorem integral_square_sub (μ : ProbabilityMeasure (SpinConfiguration N))
    (A : C(SpinConfiguration N,ℂ)) (z : ℂ) :
    (∫ σ, ‖A σ - z‖^2 ∂μ.toMeasure) = (∫ σ, ‖A σ‖^2 ∂μ.toMeasure) -
      2 * ⟪z,∫ σ, A σ ∂μ.toMeasure⟫_ℝ + ‖z‖^2 := by
  have hi : Integrable A μ.toMeasure :=
    A.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hsq : Integrable (fun σ => ‖A σ‖^2) μ.toMeasure :=
    (A.continuous.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hz := (hi.const_inner (𝕜 := ℝ) z).const_mul (2 : ℝ)
  have hsub : Integrable (fun σ => ‖A σ‖^2 - 2 * ⟪z,A σ⟫_ℝ) μ.toMeasure := hsq.sub hz
  simp_rw [norm_sub_sq_real,real_inner_comm z _]
  rw [integral_add hsub (integrable_const _),integral_sub hsq hz,integral_const_mul,
    integral_inner (𝕜 := ℝ) hi,integral_const,probReal_univ,one_smul]

theorem IsAverage.square_sub (hA : IsAverage i j A) (ht : IsTranslationInvariant μ) (m : ℝ) :
    (∫ σ, ‖A σ - (m : ℂ)‖^2 ∂μ.toMeasure) =
      (∫ σ, ‖A σ‖^2 ∂μ.toMeasure) - 2 * m * magnetization μ i + m^2 := by
  have he : ⟪(m : ℂ),∫ σ, A σ ∂μ.toMeasure⟫_ℝ = m * magnetization μ i := by
    rw [hA.integral ht,real_inner_eq_re_inner ℂ,RCLike.inner_apply',Complex.conj_ofReal]
    change ((m : ℂ) * ((magnetization μ i : ℂ) + Complex.I * (magnetization μ j : ℂ))).re = _
    simp
  rw [integral_square_sub,he,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_assoc]

theorem IsAverage.mean_sq_le (hA : IsAverage i j A) (ht : IsTranslationInvariant μ) :
    (magnetization μ i)^2 + (magnetization μ j)^2 ≤ ∫ σ, ‖A σ‖^2 ∂μ.toMeasure := by
  have hn : 0 ≤ ∫ σ, ‖A σ - (∫ τ, A τ ∂μ.toMeasure)‖^2 ∂μ.toMeasure :=
    integral_nonneg fun _ => sq_nonneg _
  rw [integral_square_sub,real_inner_self_eq_norm_sq,hA.integral ht,Complex.sq_norm,
    Complex.normSq_apply] at hn
  simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,
    Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,mul_zero,sub_zero,add_zero,
    zero_add] at hn
  linarith only [hn]

theorem IsAverage.square_sub_le (hA : IsAverage i j A) (ht : IsTranslationInvariant μ)
    {m : ℝ} (hm : 0 ≤ m) (hle : m ≤ magnetization μ i) :
    (∫ σ, ‖A σ - (m : ℂ)‖^2 ∂μ.toMeasure) ≤ (∫ σ, ‖A σ‖^2 ∂μ.toMeasure) - m^2 := by
  rw [hA.square_sub ht]
  linarith only [mul_le_mul_of_nonneg_left hle hm]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden
