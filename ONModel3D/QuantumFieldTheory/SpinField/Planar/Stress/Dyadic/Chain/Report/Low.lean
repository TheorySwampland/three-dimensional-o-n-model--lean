module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Report.Power

/-!
# Comparing the low frequencies of two magnetic tables

The loss from summing all ordered sensor labels is controlled by the
one-norm of the frequency vector.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain


open MeasureTheory Filter
open scoped Topology
namespace Report

variable {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
  {ν : ProbabilityMeasure Ω} {S T : I → Ω → ℝ} {c B R δ : ℝ} {n : ℕ}

open StatisticalMechanics.Cylinder.Characteristic (wave)

def transform (ν : ProbabilityMeasure Ω) (S : I → Ω → ℝ) (ξ : I → ℝ) :=
  ∫ ω, wave (phase S ξ ω) ∂ν.toMeasure

def approximant (ν : ProbabilityMeasure Ω) (S : I → Ω → ℝ)
    (ξ : I → ℝ) (n : ℕ) : ℂ :=
  ∫ ω, polynomial n (phase S ξ ω) ∂ν.toMeasure

theorem wave_one (s : ℝ) : ‖wave s‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem wave_measurable : Measurable wave := by unfold wave; fun_prop

theorem wave_integrable (h : ∀ i, Posterior.Controlled ν c B (S i)) (ξ : I → ℝ) :
    Integrable (fun ω => wave (phase S ξ ω)) ν.toMeasure :=
  (integrable_const (1 : ℝ)).mono' (wave_measurable.comp
    (measurable_phase h ξ)).aestronglyMeasurable (Eventually.of_forall fun _ => (wave_one _).le)

theorem polynomial_eq (n : ℕ) (s : ℝ) :
    polynomial n s =
      ∑ m ∈ Finset.range n, (Complex.I ^ m / m.factorial) * (↑(s ^ m) : ℂ) := by
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Complex.ofReal_pow, mul_pow]
  ring

theorem polynomial_integrable (hc : 0 < c) (h : ∀ i, Posterior.Controlled ν c B (S i))
    (ξ : I → ℝ) (n : ℕ) :
    Integrable (fun ω => polynomial n (phase S ξ ω)) ν.toMeasure := by
  simp only [polynomial_eq]
  exact integrable_finsetSum _ fun m _ =>
    ((power_integrable hc h ξ m).ofReal (𝕜 := ℂ)).const_mul _

theorem approximant_eq (hc : 0 < c) (h : ∀ i, Posterior.Controlled ν c B (S i))
    (ξ : I → ℝ) (n : ℕ) :
    approximant ν S ξ n = ∑ m ∈ Finset.range n, Complex.I ^ m / m.factorial *
      ↑(∫ ω, phase S ξ ω ^ m ∂ν.toMeasure) := by
  simp only [approximant, polynomial_eq]
  have he := integral_finsetSum (Finset.range n) (fun m _ =>
    ((power_integrable hc h ξ m).ofReal (𝕜 := ℂ)).const_mul (Complex.I ^ m / m.factorial))
  simp only [integral_const_mul, integral_ofReal] at he
  exact he

theorem Moments.approximant_bound (h : Moments ν S T n δ) (hd : 0 ≤ δ) (hc : 0 < c)
    (hs : ∀ i, Posterior.Controlled ν c B (S i))
    (ht : ∀ i, Posterior.Controlled ν c B (T i)) (ξ : I → ℝ) :
    ‖approximant ν S ξ n - approximant ν T ξ n‖ ≤ Real.exp (∑ i, |ξ i|) * δ := by
  rw [approximant_eq hc hs, approximant_eq hc ht, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (Real.sum_le_exp_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg (ξ i)) n) hd)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun m hm => ?_
  rw [← mul_sub, norm_mul, norm_div, norm_pow, Complex.norm_I, one_pow, Complex.norm_natCast,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (h.power hc hs ht ξ (Finset.mem_range.mp hm))
    (by positivity : (0 : ℝ) ≤ 1 / m.factorial)).trans_eq (by ring)

theorem wave_error (hc : 0 < c) (h : ∀ i, Posterior.Controlled ν c B (S i))
    (ξ : I → ℝ) (n : ℕ) :
    ‖transform ν S ξ - approximant ν S ξ n‖ ≤
      Real.exp ((∑ i, |ξ i|) ^ 2 / c) * (1 + Fintype.card I * B) / (2 : ℝ) ^ n := by
  rw [transform, approximant, ← integral_sub (wave_integrable h ξ)
    (polynomial_integrable hc h ξ n)]
  let K := Real.exp ((∑ i, |ξ i|) ^ 2 / c) / (2 : ℝ) ^ n
  refine (norm_integral_le_of_norm_le ((integrable_mass h).const_mul K)
    (Eventually.of_forall fun ω => (wave_geometric n _).trans
      ((div_le_div_of_nonneg_right (exp_phase hc S ξ ω) (by positivity)).trans_eq
        (by dsimp only [K]; ring)))).trans ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (integral_mass h)
    (by dsimp [K]; positivity : 0 ≤ K)).trans_eq (by dsimp only [K]; ring)

def allowance (m n : ℕ) (c B R δ : ℝ) : ℝ :=
  2 * (Real.exp (R ^ 2 / c) * (1 + m * B) / (2 : ℝ) ^ n) + Real.exp R * δ

theorem allowance_nonneg (m n : ℕ) (c B R δ : ℝ) (hB : 0 ≤ B) (hd : 0 ≤ δ) :
    0 ≤ allowance m n c B R δ := by
  unfold allowance
  positivity

theorem Moments.transform_bound (h : Moments ν S T n δ) (hd : 0 ≤ δ)
    (hc : 0 < c) (hB : 0 ≤ B) (hs : ∀ i, Posterior.Controlled ν c B (S i))
    (ht : ∀ i, Posterior.Controlled ν c B (T i))
    {ξ : I → ℝ} (hξ : ∑ i, |ξ i| ≤ R) :
    ‖transform ν S ξ - transform ν T ξ‖ ≤ allowance (Fintype.card I) n c B R δ := by
  let a := approximant ν S ξ n
  let b := approximant ν T ξ n
  have he := dist_triangle (transform ν S ξ) a (transform ν T ξ)
  have he' := dist_triangle a b (transform ν T ξ)
  rw [dist_comm b] at he'
  simp only [dist_eq_norm] at he he'
  have h₁ := wave_error hc hs ξ n
  have h₂ := wave_error hc ht ξ n
  have h₃ := h.approximant_bound hd hc hs ht ξ
  change ‖transform ν S ξ - a‖ ≤ _ at h₁
  change ‖transform ν T ξ - b‖ ≤ _ at h₂
  change ‖a - b‖ ≤ _ at h₃
  refine le_trans (b := allowance (Fintype.card I) n c B (∑ i, |ξ i|) δ) ?_ ?_
  · unfold allowance
    linarith
  unfold allowance
  gcongr

end Report

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
