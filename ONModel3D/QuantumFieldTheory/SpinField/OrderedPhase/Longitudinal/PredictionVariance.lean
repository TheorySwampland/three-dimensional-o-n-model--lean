module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.PredictionError
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! The two approximation errors in longitudinal-zero/proof.md, lines 84–102.
Multiplication by the square roots of the record weights puts both errors
and the variance comparison into the same Euclidean-valued L² space. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open MeasureTheory

variable {Ω I : Type*} [Fintype I] [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {p : Ω → I → ℝ} (hp : ∀ i, Continuous (fun x => p x i)) (hn : ∀ x i, 0 ≤ p x i)

include hp hn

theorem sqrt_sum_record_add_le {F G : I → Ω → ℝ}
    (hF : ∀ i, Continuous (F i)) (hG : ∀ i, Continuous (G i)) :
    √(∑ i, ∫ x, p x i * (F i x + G i x)^2 ∂μ) ≤
      √(∑ i, ∫ x, p x i * (F i x)^2 ∂μ) + √(∑ i, ∫ x, p x i * (G i x)^2 ∂μ) := by
  let w (H : I → Ω → ℝ) (x : Ω) : EuclideanSpace ℝ I :=
    WithLp.toLp 2 (fun i => √(p x i) * H i x)
  have hc {H : I → Ω → ℝ} (hH : ∀ i, Continuous (H i)) : Continuous (w H) :=
    (PiLp.continuous_toLp 2 (fun _ : I => ℝ)).comp
      (continuous_pi fun i => (hp i).sqrt.mul (hH i))
  have he {H : I → Ω → ℝ} (hH : ∀ i, Continuous (H i)) :
      √(∑ i, ∫ x, p x i * (H i x)^2 ∂μ) = lpNorm (w H) 2 μ := by
    rw [← integral_finsetSum _ (f := fun i x => p x i * (H i x)^2) (fun i _ =>
      ((hp i).mul ((hH i).pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _))]
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      (hc hH).aestronglyMeasurable, Real.sqrt_eq_rpow]
    norm_num only [ENNReal.toReal_ofNat, Real.rpow_two, one_div]
    simp only [EuclideanSpace.real_norm_sq_eq, w, mul_pow, Real.sq_sqrt (hn _ _)]
  have hadd : w (fun i x => F i x + G i x) = w F + w G := by
    funext x
    apply PiLp.ext
    intro i
    exact mul_add _ _ _
  rw [he (H := fun i x => F i x + G i x) (fun i => (hF i).add (hG i)), he hF, he hG, hadd]
  exact lpNorm_add_le ((hc hF).memLp_of_hasCompactSupport (.of_compactSpace _)) (by norm_num)

theorem predictionError_le_of_variance {A B : Ω → ℝ} {V Z : I → Ω → ℝ} {e : ℝ}
    (hs : ∀ x, ∑ i, p x i = 1) (hA : Continuous A) (hB : Continuous B)
    (hV : ∀ i, Continuous (V i)) (hZ : ∀ i, Continuous (Z i))
    (hv : ∃ a : I → ℝ, ∀ i, (∫ x, p x i * (V i x - a i)^2 ∂μ) ≤
      ∫ x, p x i * (Z i x)^2 ∂μ)
    (hVA : (∑ i, ∫ x, p x i * (V i x - A x)^2 ∂μ) ≤ e^2)
    (hZB : (∑ i, ∫ x, p x i * (Z i x - B x)^2 ∂μ) ≤ e^2) (he : 0 ≤ e) :
    √(predictionError μ p A (estimate μ p A)) ≤ 2 * e + √(∫ x, B x^2 ∂μ) := by
  obtain ⟨a, ha⟩ := hv
  have h₁ := sqrt_sum_record_add_le μ hp hn (F := fun i x => A x - V i x)
    (G := fun i x => V i x - a i) (fun i => hA.sub (hV i))
    (fun i => (hV i).sub continuous_const)
  simp only [sub_add_sub_cancel, sub_sq_comm (A _) (V _ _)] at h₁
  have h₂ := sqrt_sum_record_add_le μ hp hn (F := fun i x => Z i x - B x)
    (G := fun _ => B) (fun i => (hZ i).sub hB) (fun _ => hB)
  simp only [sub_add_cancel] at h₂
  rw [sum_record_integral μ hp hs (F := fun x => B x^2) (hB.pow 2)] at h₂
  have hb := Real.sqrt_le_sqrt (Finset.sum_le_sum (s := Finset.univ) (fun i _ => ha i))
  refine (Real.sqrt_le_sqrt (predictionError_min μ hp hn hs hA a)).trans (h₁.trans ?_)
  have h₃ := Real.sqrt_le_iff.mpr ⟨he, hVA⟩
  have h₄ := Real.sqrt_le_iff.mpr ⟨he, hZB⟩
  rw [two_mul, add_assoc]
  exact add_le_add h₃ (hb.trans (h₂.trans (add_le_add h₄ le_rfl)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
