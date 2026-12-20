module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! The neutral reading in embedding/charge-axis.md, lines 19–22.
Convergence in mean square gives convergence in measure. On each
almost surely convergent subsequence the reading is uniformly bounded. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden

open MeasureTheory Filter
open scoped Topology ComplexConjugate

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {A : ℕ → Ω → ℂ} {X : Ω → ℂ} {m : ℝ}

private theorem norm_sub_sq_bound {z : ℂ} (hz : ‖z‖ ≤ 1) (w : ℂ) :
    ‖‖z - w‖ ^ 2‖ ≤ (1 + ‖w‖) ^ 2 := by
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by gcongr)) _

theorem tendsto_integral_norm_sub_sq_of_ae (hA : ∀ n, Measurable (A n))
    (hb : ∀ n σ, ‖A n σ‖ ≤ 1)
    (hae : ∀ᵐ σ ∂μ, Tendsto (fun n => A n σ) atTop (𝓝 (m : ℂ))) :
    Tendsto (fun n => ∫ σ, ‖A n σ - (m : ℂ)‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have hlim : ∀ᵐ σ ∂μ, Tendsto (fun n => ‖A n σ - (m : ℂ)‖ ^ 2) atTop (𝓝 0) := by
    filter_upwards [hae] with σ hσ
    simpa using ((hσ.sub_const (m : ℂ)).norm.pow 2)
  simpa using tendsto_integral_of_dominated_convergence
    (F := fun n σ => ‖A n σ - (m : ℂ)‖ ^ 2) (f := fun _ => (0 : ℝ))
    (fun _ => (1 + ‖(m : ℂ)‖) ^ 2)
    (fun n => (((hA n).sub measurable_const).norm.pow_const 2).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun σ => norm_sub_sq_bound (hb n σ) _) hlim

theorem tendsto_integral_norm_sq_of_ae (hA : ∀ n, Measurable (A n))
    (hb : ∀ n σ, ‖A n σ‖ ≤ 1)
    (hae : ∀ᵐ σ ∂μ, Tendsto (fun n => A n σ) atTop (𝓝 (m : ℂ))) :
    Tendsto (fun n => ∫ σ, ‖A n σ‖ ^ 2 ∂μ) atTop (𝓝 (m ^ 2)) := by
  have hlim : ∀ᵐ σ ∂μ, Tendsto (fun n => ‖A n σ‖ ^ 2) atTop (𝓝 (m ^ 2)) := by
    filter_upwards [hae] with σ hσ
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hσ.norm.pow 2
  have hbound (n : ℕ) (σ : Ω) : ‖‖A n σ‖ ^ 2‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (norm_nonneg _) (hb n σ)
  simpa using tendsto_integral_of_dominated_convergence
    (F := fun n σ => ‖A n σ‖ ^ 2) (f := fun _ => m ^ 2) (fun _ => 1)
    (fun n => ((hA n).norm.pow_const 2).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ (hbound n)) hlim

private theorem tendstoInMeasure_of_norm_sub_sq (hA : ∀ n, Measurable (A n))
    (hb : ∀ n σ, ‖A n σ‖ ≤ 1)
    (ht : Tendsto (fun n => ∫ σ, ‖A n σ - (m : ℂ)‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure μ A atTop (fun _ => (m : ℂ)) := by
  refine tendstoInMeasure_iff_measureReal_norm.mpr fun ε hε => ?_
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_)
    (show Tendsto (fun n => (∫ σ, ‖A n σ - (m : ℂ)‖ ^ 2 ∂μ) / ε ^ 2) atTop (𝓝 0) by
      simpa using ht.div_const (ε ^ 2))
  have hi : Integrable (fun σ => ‖A n σ - (m : ℂ)‖ ^ 2) μ :=
    Integrable.of_bound (((hA n).sub measurable_const).norm.pow_const 2).aestronglyMeasurable
      ((1 + ‖(m : ℂ)‖) ^ 2) (ae_of_all _ fun σ => norm_sub_sq_bound (hb n σ) _)
  apply (le_div_iff₀ (sq_pos_of_pos hε)).mpr
  rw [mul_comm]
  refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun _ => sq_nonneg _) hi (ε ^ 2))
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact measureReal_mono fun _ hx => pow_le_pow_left₀ hε.le hx 2

theorem tendsto_reading_neutral (hA : ∀ n, Measurable (A n)) (hb : ∀ n σ, ‖A n σ‖ ≤ 1)
    (hX : Measurable X) {B : ℝ} (hx : ∀ σ, ‖X σ‖ ≤ B)
    (ht : Tendsto (fun n => ∫ σ, ‖A n σ - (m : ℂ)‖ ^ 2 ∂μ) atTop (𝓝 0)) (l : ℕ) :
    Tendsto (fun n => ∫ σ, (X σ * conj (A n σ ^ l)).re ∂μ) atTop
      (𝓝 ((∫ σ, (X σ).re ∂μ) * m ^ l)) := by
  have hm := tendstoInMeasure_of_norm_sub_sq hA hb ht
  rw [← integral_mul_const]
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ks, _, hks⟩ := (hm.comp hns).exists_seq_tendsto_ae
  refine ⟨ks, tendsto_integral_of_dominated_convergence (fun _ => B) ?_
    (integrable_const _) ?_ ?_⟩
  · intro n
    exact (Complex.continuous_re.measurable.comp (hX.mul
      (Complex.continuous_conj.measurable.comp ((hA (ns (ks n))).pow_const l)))).aestronglyMeasurable
  · intro n
    filter_upwards with σ
    rw [Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (hb _ σ))).trans (hx σ)
  · filter_upwards [hks] with σ hσ
    have h := Complex.continuous_re.continuousAt.tendsto.comp
      ((Complex.continuous_conj.continuousAt.tendsto.comp (hσ.pow l)).const_mul (X σ))
    simpa only [Function.comp_def, ← Complex.ofReal_pow, Complex.conj_ofReal,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using h

theorem tendsto_integral_neutral (hA : ∀ n, Measurable (A n)) (hb : ∀ n σ, ‖A n σ‖ ≤ 1)
    (hX : Measurable X) (hx : ∀ σ, ‖X σ‖ ≤ 1)
    (ht : Tendsto (fun n => ∫ σ, ‖A n σ - (m : ℂ)‖ ^ 2 ∂μ) atTop (𝓝 0)) (l : ℕ) :
    Tendsto (fun n => ∫ σ, (X σ ^ l * conj (A n σ ^ l)).re ∂μ) atTop
      (𝓝 ((∫ σ, (X σ ^ l).re ∂μ) * m ^ l)) :=
  tendsto_reading_neutral hA hb (X := fun σ => X σ ^ l) (hX.pow_const l)
    (B := 1) (fun σ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hx σ)) ht l

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden
