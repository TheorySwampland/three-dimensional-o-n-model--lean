module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Ring

/-! Transfer from smooth approximations to indicator tests in
longitudinal-zero/proof.md, line 33 and sparse.md, lines 83–87.
The probability space is fixed, but the approximations may depend on
the prescribed mean-square error. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open Filter MeasureTheory
open scoped Topology NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {E : Type*} [NormedAddCommGroup E]
  [MeasurableSpace E] [OpensMeasurableSpace E]

private theorem abs_integral_mul_of_sq_le {μ : Measure Ω} {f g : Ω → ℝ} {A D : ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (ha : (∫ x, f x ^ 2 ∂μ) ≤ A) (hd : (∫ x, g x ^ 2 ∂μ) ≤ D) :
    |∫ x, f x * g x ∂μ| ≤ Real.sqrt A * Real.sqrt D := by
  have hh := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (show MemLp f (ENNReal.ofReal 2) μ by norm_num; exact hf)
    (show MemLp g (ENNReal.ofReal 2) μ by norm_num; exact hg)
  refine abs_integral_le_integral_abs.trans (le_trans ?_
    (mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hd)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  simpa only [abs_mul, Real.norm_eq_abs, Real.rpow_two, sq_abs, Real.sqrt_eq_rpow] using hh

variable (μ : Measure Ω) [IsProbabilityMeasure μ] {C d : ℝ} {H : E → ℝ} {K : ℝ≥0}

theorem abs_integral_mul_test_sub_le {B B' : Ω → ℝ} {z z' : Ω → E}
    (hH : ∀ y, |H y| ≤ 1) (hK : LipschitzWith K H)
    (hB : Measurable B) (hB' : Measurable B') (hz : Measurable z) (hz' : Measurable z')
    (hB2 : Integrable (fun x => B x ^ 2) μ)
    (hdB2 : Integrable (fun x => (B x - B' x)^2) μ)
    (hdz2 : Integrable (fun x => ‖z x - z' x‖^2) μ)
    (hC : (∫ x, B x ^ 2 ∂μ) ≤ C)
    (hdB : (∫ x, (B x - B' x)^2 ∂μ) ≤ d)
    (hdz : (∫ x, ‖z x - z' x‖^2 ∂μ) ≤ d) :
    |(∫ x, B x * H (z x) ∂μ) - (∫ x, B' x * H (z' x) ∂μ)| ≤
      Real.sqrt d + Real.sqrt C * (K : ℝ) * Real.sqrt d := by
  let G := fun x => H (z x)
  let G' := fun x => H (z' x)
  have hmem {w : Ω → E} (hw : Measurable w) : MemLp (fun x => H (w x)) 2 μ :=
    MemLp.of_bound (hK.continuous.measurable.comp hw).aestronglyMeasurable 1
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hH (w x))
  have hg : MemLp G 2 μ := hmem hz
  have hg' : MemLp G' 2 μ := hmem hz'
  have hb : MemLp B 2 μ := (memLp_two_iff_integrable_sq hB.aestronglyMeasurable).mpr hB2
  have he : MemLp (B - B') 2 μ :=
    (memLp_two_iff_integrable_sq (hB.sub hB').aestronglyMeasurable).mpr hdB2
  have hb' : MemLp B' 2 μ := by simpa only [sub_sub_cancel] using hb.sub he
  have h1 : (∫ x, G' x ^ 2 ∂μ) ≤ 1 := by
    calc
      _ ≤ ∫ _ : Ω, (1 : ℝ) ∂μ := by
        refine integral_mono hg'.integrable_sq (integrable_const _) fun x => ?_
        simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hH (z' x)) 2
      _ = 1 := by simp
  have h2 : (∫ x, (G x - G' x)^2 ∂μ) ≤ (K : ℝ)^2 * d := by
    calc
      _ ≤ ∫ x, (K : ℝ)^2 * ‖z x - z' x‖^2 ∂μ := by
        refine integral_mono (hg.sub hg').integrable_sq (hdz2.const_mul _) fun x => ?_
        have hk := hK.dist_le_mul (z x) (z' x)
        rw [Real.dist_eq, dist_eq_norm] at hk
        simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hk 2
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hdz (sq_nonneg _)
  change |(∫ x, (B * G) x ∂μ) - (∫ x, (B' * G') x ∂μ)| ≤ _
  calc
    _ = |∫ x, ((B - B') * G') x + (B * (G - G')) x ∂μ| := by
      rw [← integral_sub (hb.integrable_mul hg) (hb'.integrable_mul hg')]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [Pi.mul_apply, Pi.sub_apply]
      ring
    _ ≤ _ := by
      rw [integral_add (he.integrable_mul hg') (hb.integrable_mul (hg.sub hg'))]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · simpa only [Pi.mul_apply, Real.sqrt_one, mul_one] using
          abs_integral_mul_of_sq_le he hg' hdB h1
      · have h := abs_integral_mul_of_sq_le hb (hg.sub hg') hC h2
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (show 0 ≤ (K : ℝ) from K.property),
          ← mul_assoc] at h
        exact h

/-- Approximating pairs may be chosen separately at every positive tolerance.
Only the estimates for that tolerance must hold eventually along the filter. -/
theorem tendsto_integral_mul_test_of_approx {ι : Type*} {l : Filter ι}
    {B : ι → Ω → ℝ} {z : ι → Ω → E}
    (hH : ∀ y, |H y| ≤ 1) (hK : LipschitzWith K H)
    (hB : ∀ i, Measurable (B i)) (hz : ∀ i, Measurable (z i))
    (hC : ∀ᶠ i in l, Integrable (fun x => B i x ^ 2) μ ∧ (∫ x, B i x ^ 2 ∂μ) ≤ C)
    (happrox : ∀ d : ℝ, 0 < d → ∃ (B' : ι → Ω → ℝ) (z' : ι → Ω → E),
      (∀ i, Measurable (B' i)) ∧ (∀ i, Measurable (z' i)) ∧
      (∀ᶠ i in l, Integrable (fun x => (B i x - B' i x)^2) μ ∧
        Integrable (fun x => ‖z i x - z' i x‖^2) μ ∧
        (∫ x, (B i x - B' i x)^2 ∂μ) ≤ d ∧ (∫ x, ‖z i x - z' i x‖^2 ∂μ) ≤ d) ∧
      Tendsto (fun i => ∫ x, B' i x * H (z' i x) ∂μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, B i x * H (z i x) ∂μ) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h0 : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun d : ℝ => Real.sqrt d + Real.sqrt C * (K : ℝ) * Real.sqrt d)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.sqrt_zero, mul_zero, add_zero] using
      h0.sqrt.add (h0.sqrt.const_mul (Real.sqrt C * (K : ℝ)))
  have hp : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  obtain ⟨d, hd, he⟩ := (hp.and (ht.eventually (gt_mem_nhds (half_pos hε)))).exists
  obtain ⟨B', z', hB', hz', hdiff, hlim⟩ := happrox d hd
  filter_upwards [hC, hdiff, Metric.tendsto_nhds.mp hlim (ε / 2) (half_pos hε)]
    with i hi hdi hli
  obtain ⟨hB2, hbound⟩ := hi
  obtain ⟨hdB2, hdz2, hdB, hdz⟩ := hdi
  have hb := abs_integral_mul_test_sub_le μ hH hK (hB i) (hB' i) (hz i) (hz' i)
    hB2 hdB2 hdz2 hbound hdB hdz
  rw [← Real.dist_eq] at hb
  exact (dist_triangle _ _ _).trans_lt
    ((add_lt_add (hb.trans_lt he) hli).trans_eq (add_halves ε))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
