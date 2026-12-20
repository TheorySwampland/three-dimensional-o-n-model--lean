module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.RecordDifference
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.NetLimit
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.RecordExtension
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.SignalClip
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-! The fixed-scale low-frequency term in longitudinal-zero/sparse.md, lines 74–87.
Clip the real signal before applying weak convergence to the independent limit.
The truncation errors are controlled by the second moments. The finite net and
the record extension then give uniformity even as the set of records changes. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem clip_test_error {μ : Measure Ω} [IsFiniteMeasure μ] {M : ℝ}
    {b w : Ω → ℝ} (hM : 0 < M) (hb : Measurable b)
    (hb₂ : Integrable (fun x => b x ^ 2) μ) (hw : Measurable w) (hw₁ : ∀ x, |w x| ≤ 1) :
    |(∫ x, b x * w x ∂μ) - ∫ x, truncate M (b x) 0 * w x ∂μ| ≤
      2 * (∫ x, b x ^ 2 ∂μ) / M := by
  simpa only [zero_pow (by decide : 2 ≠ 0), integral_zero, add_zero] using
    abs_integral_sub_truncate_mul_le μ hM hb (r := fun _ => 0) measurable_const
      hb₂ (integrable_const _) hw hw₁

variable {ι E : Type*} {l : Filter ι} {μ : ProbabilityMeasure Ω}
    {ν : ProbabilityMeasure ℝ} {C : ℝ} {B : ι → Ω → ℝ}

section Weak

variable [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {ρ : ProbabilityMeasure E} {z : ι → Ω → E} {f : E → ℝ}

private theorem tendsto_clipped_test (hz : ∀ i, Measurable (z i)) (hB : ∀ i, Measurable (B i))
    (hweak : Tendsto (fun i => μ.map (fun x => (B i x, z i x))) l (𝓝 (ν.prod ρ)))
    (hf : ∀ x, |f x| ≤ 1) (hfc : Continuous f) {M : ℝ} (hM : 0 < M) :
    Tendsto (fun i => ∫ x, truncate M (B i x) 0 * f (z i x) ∂μ.toMeasure) l
      (𝓝 ((∫ y, truncate M y 0 ∂ν.toMeasure) * ∫ y, f y ∂ρ.toMeasure)) := by
  let g := fun p : ℝ × E => truncate M p.1 0 * f p.2
  have hg : Continuous g := by
    simp only [g, truncate, ite_eq_left hM.le]
    exact (continuous_const.max (continuous_const.min continuous_fst)).mul
      (hfc.comp continuous_snd)
  have hb (p : ℝ × E) : |g p| ≤ M := by
    rw [show g p = truncate M p.1 0 * f p.2 from rfl, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hf _)).trans (abs_truncate_le hM _ _)
  let G : (ℝ × E) →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨g, hg⟩ (M + M)
    (fun p q => (Real.dist_eq _ _).trans_le ((abs_sub _ _).trans (add_le_add (hb p) (hb q))))
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak G
  have hi (i : ι) :
      (∫ p, G p ∂(μ.map (fun x => (B i x, z i x))).toMeasure) =
        ∫ x, truncate M (B i x) 0 * f (z i x) ∂μ.toMeasure :=
    integral_map ((hB i).prodMk (hz i)).aemeasurable G.continuous.aestronglyMeasurable
  have hl : (∫ p, G p ∂(ν.prod ρ).toMeasure) =
      (∫ y, truncate M y 0 ∂ν.toMeasure) * ∫ y, f y ∂ρ.toMeasure :=
    integral_prod_mul (fun y => truncate M y 0) f
  rw [← hl]
  exact ht.congr hi

theorem tendsto_weak_test (hz : ∀ i, Measurable (z i)) (hB : ∀ i, Measurable (B i))
    (hB₂ : ∀ᶠ i in l, Integrable (fun x => (B i x)^2) μ.toMeasure ∧
      (∫ x, (B i x)^2 ∂μ.toMeasure) ≤ C)
    (hweak : Tendsto (fun i => μ.map (fun x => (B i x, z i x))) l (𝓝 (ν.prod ρ)))
    (hν : (∫ y, y ∂ν.toMeasure) = 0) (hν₂ : Integrable (fun y => y ^ 2) ν.toMeasure)
    (hf : ∀ x, |f x| ≤ 1) (hfc : Continuous f) :
    Tendsto (fun i => ∫ x, B i x * f (z i x) ∂μ.toMeasure) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hδ : 0 < ε / 3 := by positivity
  have hsmall (b : ℝ) : ∀ᶠ M : ℝ in atTop, 2 * b / M < ε / 3 :=
    (show Tendsto (fun M : ℝ => 2 * b / M) atTop (𝓝 0) from
      tendsto_const_nhds.div_atTop tendsto_id).eventually (gt_mem_nhds hδ)
  obtain ⟨M, hM, h₁, h₂⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((hsmall C).and (hsmall (∫ y, y^2 ∂ν.toMeasure)))).exists
  have hmean : |∫ y, truncate M y 0 ∂ν.toMeasure| < ε / 3 := by
    have h := clip_test_error (μ := ν.toMeasure) (b := fun y => y) (w := fun _ => 1)
      hM measurable_id hν₂ measurable_const (fun _ => le_of_eq (abs_one))
    simpa only [mul_one, hν, zero_sub, abs_neg] using h.trans_lt h₂
  have hfm : |∫ y, f y ∂ρ.toMeasure| ≤ 1 := by
    simpa only [Real.norm_eq_abs, probReal_univ, one_mul] using
      norm_integral_le_of_norm_le_const (μ := ρ.toMeasure) (f := f) (C := 1)
        (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hf x))
  have hlim : dist ((∫ y, truncate M y 0 ∂ν.toMeasure) * ∫ y, f y ∂ρ.toMeasure) 0 < ε / 3 := by
    rw [Real.dist_eq, sub_zero, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hfm).trans_lt hmean
  have ht := tendsto_clipped_test hz hB hweak hf hfc hM
  filter_upwards [hB₂, Metric.tendsto_nhds.mp ht _ hδ] with i hi htest
  have herr : dist (∫ x, B i x * f (z i x) ∂μ.toMeasure)
      (∫ x, truncate M (B i x) 0 * f (z i x) ∂μ.toMeasure) < ε / 3 := by
    rw [Real.dist_eq]
    refine (clip_test_error hM (hB i) hi.1 (w := fun x => f (z i x))
      (hfc.measurable.comp (hz i)) (fun x => hf _)).trans_lt ?_
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hi.2 zero_le_two) hM.le).trans_lt h₁
  refine (dist_triangle4 _ (∫ x, truncate M (B i x) 0 * f (z i x) ∂μ.toMeasure)
    ((∫ y, truncate M y 0 ∂ν.toMeasure) * ∫ y, f y ∂ρ.toMeasure) _).trans_lt ?_
  linarith only [herr, htest, hlim]

end Weak

theorem uniform_low_response [NormedAddCommGroup E] [ProperSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {ρ : ProbabilityMeasure E} {z : ι → Ω → E}
    {I : ι → Type*} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    {u : ∀ i, Ω → EuclideanSpace ℝ (I i)} {t η a : ℝ} {R : ι → ℝ}
    (hz : ∀ i, Measurable (z i)) (hB : ∀ i, Measurable (B i))
    (hz₂ : ∀ᶠ i in l, Integrable (fun x => ‖z i x‖^2) μ.toMeasure ∧
      (∫ x, ‖z i x‖^2 ∂μ.toMeasure) ≤ C)
    (hB₂ : ∀ᶠ i in l, Integrable (fun x => (B i x)^2) μ.toMeasure ∧
      (∫ x, (B i x)^2 ∂μ.toMeasure) ≤ C)
    (hweak : Tendsto (fun i => μ.map (fun x => (B i x, z i x))) l (𝓝 (ν.prod ρ)))
    (hν : (∫ y, y ∂ν.toMeasure) = 0) (hν₂ : Integrable (fun y => y ^ 2) ν.toMeasure)
    (hη : 0 < η) (ht : 0 < t) (hR : Tendsto R l atTop)
    (hu : ∀ᶠ i in l, ∀ x j, a + R i * u i x j ∈ Set.Icc η (1 - η))
    (hd : ∀ᶠ i in l, ∀ x y, dist (u i x) (u i y) ≤ dist (z i x) (z i y))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ h : (I i → Record) → ℝ, (∀ ω, |h ω| ≤ 1) →
      |∫ x, B i x * response (t^2 / (R i)^2) a (R i) h (u i x) ∂μ.toMeasure| < ε := by
  have hall := uniform_lipschitz_limit (K := (2 * Real.sqrt (2/η) * t).toNNReal)
    hz hB hz₂ hB₂ (fun _ hf hL => tendsto_weak_test hz hB hB₂ hweak hν hν₂ hf hL.continuous) hε
  filter_upwards [hall, hu, hd, hR.eventually (eventually_ge_atTop t)] with i hi hui hdi hti
  intro h hh
  obtain ⟨F, hF, hL, he⟩ := exists_record_extension hη ht hti hui hdi h hh
  have hiF := hi F hF hL
  simp_rw [he] at hiF
  exact hiF

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
