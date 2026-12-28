module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Report.Fourier

/-!
# Gaussian smoothing of close magnetic moments

The comparison is uniform in all real report values. Neither the
dimension nor the order is fixed. The coordinate box is used only
for the Fourier variable.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain


open MeasureTheory Filter
open scoped Topology
namespace Report

open StatisticalMechanics.FixedCenter.Large.Window (noise)

variable {I : Type} [Fintype I] {Ω : Type*} [MeasurableSpace Ω]
    {ν : ProbabilityMeasure Ω} {S T : I → Ω → ℝ} {c B R δ : ℝ} {n : ℕ}

theorem transform_le_one (ν : ProbabilityMeasure Ω) (S : I → Ω → ℝ) (ξ : I → ℝ) :
    ‖transform ν S ξ‖ ≤ 1 := by
  refine (norm_integral_le_of_norm_le (integrable_const (1 : ℝ))
    (Eventually.of_forall fun ω => (wave_one (phase S ξ ω)).le)).trans_eq ?_
  simp

def error (m n : ℕ) (c B R δ : ℝ) : ℝ :=
  allowance m n c B (m * R) δ + 4 * m * Real.exp (-(R ^ 2) / 2)

theorem Moments.global_bound (h : Moments ν S T n δ) (hd : 0 ≤ δ) (hc : 0 < c)
    (hB : 0 ≤ B) (hs : ∀ i, Posterior.Controlled ν c B (S i))
    (ht : ∀ i, Posterior.Controlled ν c B (T i)) (hR : 0 ≤ R) (ξ : I → ℝ) :
    ‖transform ν S ξ - transform ν T ξ‖ ≤
      allowance (Fintype.card I) n c B (Fintype.card I * R) δ + 2 * outside R ξ := by
  by_cases hx : ∀ i, |ξ i| ≤ R
  · have hξ : ∑ i, |ξ i| ≤ Fintype.card I * R :=
      (Finset.sum_le_sum fun i _ => hx i).trans_eq (by simp)
    exact (h.transform_bound hd hc hB hs ht hξ).trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (outside_nonneg _ _)))
  push Not at hx
  obtain ⟨i, hi⟩ := hx
  have h₁ := outside_one hR hi
  refine (norm_sub_le _ _).trans ((add_le_add (transform_le_one ν S ξ)
    (transform_le_one ν T ξ)).trans ?_)
  linarith only [h₁, allowance_nonneg (Fintype.card I) n c B (Fintype.card I * R) δ hB hd]

theorem Moments.evidence_bound (h : Moments ν S T n δ) (hd : 0 ≤ δ) (hc : 0 < c)
    (hB : 0 ≤ B) (hs : ∀ i, Posterior.Controlled ν c B (S i))
    (ht : ∀ i, Posterior.Controlled ν c B (T i)) (hR : 0 ≤ R) (y : I → ℝ) :
    |evidence ν S y - evidence ν T y| ≤ error (Fintype.card I) n c B R δ := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, evidence_fourier hs,
    evidence_fourier ht, ← integral_sub (offset_integrable hs y) (offset_integrable ht y)]
  let K := allowance (Fintype.card I) n c B (Fintype.card I * R) δ
  have ho := (outside_integrable (I := I) R).const_mul (2 : ℝ)
  have hi := (integrable_const (μ := noise I) K).add ho
  refine (norm_integral_le_of_norm_le hi ?_).trans_eq ?_
  · filter_upwards with ξ
    rw [← mul_sub, norm_mul, offset, wave_one, one_mul]
    exact h.global_bound hd hc hB hs ht hR ξ
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const K) ho, integral_const, integral_const_mul, probReal_univ,
      one_smul, outside_value]
    dsimp only [K, error]
    ring

end Report

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
