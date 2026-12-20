module

public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-! Concentration under an increasing field in os/vector/endpoint.md,
lines 88 and 111–129. The observable may be constant on a whole set
of maximizers, as when only exterior spins are fixed by the field. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter

open Filter MeasureTheory
open scoped Topology

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
  {F G : X → ℝ} {x : X} {b : ℝ}

/-- On a strict sublevel set the normalized density is uniformly small. -/
private theorem density_bound (hF : Continuous F) {c : ℝ} (hc : c < F x) :
    ∃ D : ℝ → ℝ, Tendsto D atTop (𝓝 0) ∧ (∀ t, 0 ≤ D t) ∧
      ∀ᶠ t in atTop, ∀ y, F y ≤ c →
        Real.exp (t * F y) / (∫ z, Real.exp (t * F z) ∂μ) ≤ D t := by
  obtain ⟨d, hcd, hdx⟩ := exists_between hc
  let U := {y | d < F y}
  have ho : IsOpen U := isOpen_lt continuous_const hF
  have hp : 0 < μ.real U :=
    ENNReal.toReal_pos (ho.measure_ne_zero μ ⟨x, hdx⟩) (measure_ne_top _ _)
  refine ⟨fun t => Real.exp (t * (c-d)) / μ.real U, ?_,
    fun _ => div_nonneg (Real.exp_pos _).le hp.le, ?_⟩
  · have ht : Tendsto (fun t : ℝ => t * (c-d)) atTop atBot :=
      tendsto_id.atTop_mul_const_of_neg (sub_neg.mpr hcd)
    simpa using (Real.tendsto_exp_atBot.comp ht).div_const (μ.real U)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht y hy
  have hi : Integrable (fun z => Real.exp (t * F z)) μ :=
    (hF.const_mul t).rexp.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hl : μ.real U * Real.exp (t * d) ≤ ∫ z, Real.exp (t * F z) ∂μ := by
    calc
      _ = ∫ _ in U, Real.exp (t * d) ∂μ := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ z in U, Real.exp (t * F z) ∂μ :=
        setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hi.integrableOn
          ho.measurableSet fun z hz =>
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hz) ht)
      _ ≤ _ := setIntegral_le_integral hi (ae_of_all _ fun _ => (Real.exp_pos _).le)
  refine (div_le_div₀ (Real.exp_pos (t*c)).le
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy ht)) (mul_pos hp (Real.exp_pos _)) hl).trans_eq ?_
  rw [mul_sub, Real.exp_sub, div_div, mul_comm (Real.exp (t * d))]

/-- A continuous observable constant on the maximizing set converges in
expectation under exponential tilting, with no uniqueness assumption. -/
theorem tendsto_tilted_of_max (hF : Continuous F) (hG : Continuous G)
    (hmax : ∀ y, F y ≤ F x) (hval : ∀ y, F y = F x → G y = b) :
    Tendsto (fun t : ℝ => ∫ y, G y ∂μ.tilted (fun y => t * F y)) atTop (𝓝 b) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let S := {y | ε/2 ≤ |G y - b|}
  have hs : IsCompact S := (isClosed_le continuous_const (hG.sub continuous_const).abs).isCompact
  obtain ⟨c, hc, hS⟩ : ∃ c, c < F x ∧ ∀ y ∈ S, F y ≤ c := by
    by_cases h : S.Nonempty
    · obtain ⟨y, hy, htop⟩ := hs.exists_isMaxOn h hF.continuousOn
      refine ⟨F y, lt_of_le_of_ne (hmax y) (fun he => ?_), fun _ hz => htop hz⟩
      have hbad : ε/2 ≤ |G y - b| := hy
      rw [hval y he, sub_self, abs_zero] at hbad
      exact (half_pos hε).not_ge hbad
    · exact ⟨F x - 1, sub_lt_self _ one_pos, fun y hy => (h ⟨y, hy⟩).elim⟩
  obtain ⟨D, hD, hpos, hd⟩ := density_bound μ hF hc
  have hG' : Continuous (fun y => G y - b) := hG.sub continuous_const
  have hg : Integrable (fun y => |G y - b|) μ :=
    hG'.abs.integrable_of_hasCompactSupport (.of_compactSpace _)
  have ht := hD.mul_const (∫ y, |G y - b| ∂μ)
  rw [zero_mul] at ht
  filter_upwards [hd, ht.eventually_lt_const (half_pos hε)] with t hbound hsmall
  let w (y : X) := Real.exp (t * F y) / (∫ z, Real.exp (t * F z) ∂μ)
  have he : Integrable (fun y => Real.exp (t * F y)) μ :=
    (hF.const_mul t).rexp.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hw (y) : 0 ≤ w y := div_nonneg (Real.exp_pos _).le (integral_exp_pos he).le
  have hwi : Integrable w μ := he.div_const _
  have hwc : Continuous w := (hF.const_mul t).rexp.div_const _
  have hw1 : (∫ y, w y ∂μ) = 1 := by
    unfold w
    rw [integral_div, div_self (integral_exp_pos he).ne']
  have hi : Integrable (fun y => w y * G y) μ :=
    (hwc.mul hG).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (fun y => |w y * (G y - b)|) μ :=
    (hwc.mul hG').abs.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [Real.dist_eq, integral_tilted]
  change |(∫ y, w y * G y ∂μ) - b| < ε
  calc
    _ = |∫ y, w y * (G y - b) ∂μ| := by
      simp only [mul_sub, integral_sub hi (hwi.mul_const b), integral_mul_const, hw1, one_mul]
    _ ≤ ∫ y, |w y * (G y - b)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ y, w y * (ε/2) + D t * |G y - b| ∂μ := by
      refine integral_mono hj ((hwi.mul_const _).add (hg.const_mul _)) ?_
      intro y
      dsimp only
      rw [abs_mul, abs_of_nonneg (hw y)]
      rcases le_total (ε/2) |G y - b| with h | h
      · exact (mul_le_mul_of_nonneg_right (hbound y (hS y h)) (abs_nonneg _)).trans
          (le_add_of_nonneg_left (mul_nonneg (hw y) (half_pos hε).le))
      · exact (mul_le_mul_of_nonneg_left h (hw y)).trans
          (le_add_of_nonneg_right (mul_nonneg (hpos t) (abs_nonneg _)))
    _ < ε := by
      rw [integral_add (hwi.mul_const _) (hg.const_mul _), integral_mul_const, integral_const_mul,
        hw1, one_mul]
      linarith only [hsmall]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter
end
