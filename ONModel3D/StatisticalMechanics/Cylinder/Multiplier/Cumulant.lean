module

public import ONModel3D.StatisticalMechanics.Cylinder.Multiplier.Definition
import Mathlib.Tactic

/-! Separate both complex cross pairings in the covariance of squared moduli. The four remaining terms are real fourth cumulants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Multiplier

open Shape
open scoped ComplexConjugate
open MeasureTheory ProbabilityTheory

variable {N L : ℕ+} {β ρ m t : ℝ} {r : ℕ} [NeZero r] {n : ℕ}

section ComplexPair

variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [CompactSpace Ω]
  [OpensMeasurableSpace Ω]
  {μ : Measure Ω} [IsFiniteMeasure μ] {z w : Ω → ℂ}

private theorem complex_pair (hz : Continuous z) (hw : Continuous w) (μ : Measure Ω)
    [IsFiniteMeasure μ] :
    Complex.normSq (∫ x, z x * conj (w x) ∂μ) + Complex.normSq (∫ x, z x * w x ∂μ) =
      2 * (∫ x, (z x).re * (w x).re ∂μ) ^ 2 + 2 * (∫ x, (z x).re * (w x).im ∂μ) ^ 2 +
      (2 * (∫ x, (z x).im * (w x).re ∂μ) ^ 2 + 2 * (∫ x, (z x).im * (w x).im ∂μ) ^ 2) := by
  have hc : Integrable (fun x => z x * conj (w x)) μ :=
    (hz.mul hw.star).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hp : Integrable (fun x => z x * w x) μ :=
    (hz.mul hw).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi {f g : Ω → ℝ} (hf : Continuous f) (hg : Continuous g) :
      Integrable (fun x => f x * g x) μ :=
    (hf.mul hg).integrable_of_hasCompactSupport (.of_compactSpace _)
  have ha := hi (Complex.continuous_re.comp hz) (Complex.continuous_re.comp hw)
  have hb := hi (Complex.continuous_re.comp hz) (Complex.continuous_im.comp hw)
  have hd := hi (Complex.continuous_im.comp hz) (Complex.continuous_re.comp hw)
  have he := hi (Complex.continuous_im.comp hz) (Complex.continuous_im.comp hw)
  have hre {f : Ω → ℂ} (hf : Integrable f μ) :
      (∫ x, f x ∂μ).re = ∫ x, (f x).re ∂μ := (integral_re hf).symm
  have him {f : Ω → ℂ} (hf : Integrable f μ) :
      (∫ x, f x ∂μ).im = ∫ x, (f x).im ∂μ := (integral_im hf).symm
  simp only [Complex.normSq_apply, hre hc, hre hp, him hc, him hp, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]
  simp only [Function.comp_def] at ha hb hd he
  rw [integral_add ha he, integral_sub ha he, integral_add hb hd,
    integral_add hb.fun_neg hd, integral_neg]
  ring

private theorem normSq_add {T : Type*} (z : T → ℂ) :
    (fun x => Complex.normSq (z x)) =
      (fun x => (z x).re ^ 2) + (fun x => (z x).im ^ 2) := by
  funext x
  simp only [Complex.normSq_apply, Pi.add_apply, sq]

theorem covariance_normSq {a b c d : Ω → ℝ} (hz : Continuous z) (hw : Continuous w)
    (ha : (fun x => (z x).re) = centeredValue μ a)
    (hb : (fun x => (z x).im) = centeredValue μ b)
    (hc : (fun x => (w x).re) = centeredValue μ c)
    (hd : (fun x => (w x).im) = centeredValue μ d) :
    covariance (fun x => Complex.normSq (z x)) (fun x => Complex.normSq (w x)) μ -
      (Complex.normSq (∫ x, z x * conj (w x) ∂μ) + Complex.normSq (∫ x, z x * w x ∂μ)) =
      fourth μ a c + fourth μ a d + (fourth μ b c + fourth μ b d) := by
  have h {f : Ω → ℝ} (hf : Continuous f) : MemLp (fun x => f x ^ 2) 2 μ :=
    (hf.pow 2).memLp_of_hasCompactSupport (.of_compactSpace _)
  have h₁ := h (Complex.continuous_re.comp hz)
  have h₂ := h (Complex.continuous_im.comp hz)
  have h₃ := h (Complex.continuous_re.comp hw)
  have h₄ := h (Complex.continuous_im.comp hw)
  simp only [Function.comp_def] at h₁ h₂ h₃ h₄
  rw [normSq_add z, normSq_add w, covariance_add_left h₁ h₂ (h₃.add h₄),
    covariance_add_right h₁ h₃ h₄, covariance_add_right h₂ h₃ h₄, complex_pair hz hw]
  simp only [fourth, covariance, congrFun ha, congrFun hb, congrFun hc, congrFun hd, centeredValue]
  ring

end ComplexPair

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Multiplier
end
