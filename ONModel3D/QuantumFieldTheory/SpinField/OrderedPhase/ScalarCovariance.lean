module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Endpoint
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Mixing

/-! A summable truncated two-point function controls the second moment
of every finitely supported scalar test. Both the row and the column sums
of the absolute covariance kernel are bounded by the same series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open MeasureTheory
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open QFTModel.ONModel3D.StatisticalMechanics.Ising (siteProbe)

variable {ν : ProbabilityMeasure (SpinConfiguration 1)}

def truncated (ν : ProbabilityMeasure (SpinConfiguration 1)) : Site → ℝ :=
  lagCovariance ν (siteProbe 0) (siteProbe 0)

theorem truncated_eq_integral (ht : IsTranslationInvariant ν) (x y : Site) :
    truncated ν (y - x) = ∫ σ, ((σ x).val 0 - magnetization ν 0) *
      ((σ y).val 0 - magnetization ν 0) ∂ν.toMeasure := by
  let X (z : Site) (σ : SpinConfiguration 1) := (σ z).val 0
  let m := magnetization ν 0
  have hc (z) : Continuous (X z) := (siteProbe z).continuous
  have hx : Integrable (X x) ν.toMeasure :=
    (hc x).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hz : (∫ σ, X x σ - m ∂ν.toMeasure) = 0 := by
    have hm : (∫ σ, X x σ ∂ν.toMeasure) = m := stationary_siteProbe ht x
    rw [integral_sub hx (integrable_const _), hm, integral_const, probReal_univ, one_smul, sub_self]
  have hc' : Continuous (fun σ => (X 0 σ - m) * X 0 (shift (y-x) σ)) :=
    ((hc 0).sub continuous_const).mul ((hc 0).comp (continuous_shift _))
  have h := integral_map (ht x).aemeasurable hc'.aestronglyMeasurable
  rw [(ht x).map_eq] at h
  have hs : (∫ σ, (X 0 σ - m) * X 0 (shift (y-x) σ) ∂ν.toMeasure) =
      ∫ σ, (X x σ - m) * X y σ ∂ν.toMeasure := by
    simpa only [X, shift, add_zero, show x + (y-x) = y by abel] using h
  rw [truncated, lagCovariance_centered, stationary_siteProbe ht 0]
  change (∫ σ, (X 0 σ - m) * X 0 (shift (y-x) σ) ∂ν.toMeasure) =
    ∫ σ, (X x σ - m) * (X y σ - m) ∂ν.toMeasure
  simp only [hs, mul_sub]
  have hi : Integrable (fun σ => (X x σ - m) * m) ν.toMeasure :=
    (hx.sub (integrable_const m)).mul_const m
  rw [integral_sub _ hi, integral_mul_const, hz, zero_mul, sub_zero]
  exact (((hc x).sub continuous_const).mul (hc y)).integrable_of_hasCompactSupport
    (.of_compactSpace _)

theorem finite_convolution_le {K : Site → ℝ} (hs : Summable K) (S : Finset Site) (a : Site → ℝ) :
    (∑ x ∈ S, ∑ y ∈ S, a x * a y * K (y-x)) ≤
      (∑' z, |K z|) * ∑ x ∈ S, (a x)^2 := by
  have hsum (p : Site → Site → Site) (hp : ∀ x, Function.Injective (p x)) :
      (∑ x ∈ S, ∑ y ∈ S, |K (p x y)| * (a x)^2) ≤
        (∑' z, |K z|) * ∑ x ∈ S, (a x)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    rw [← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have h := Summable.sum_le_tsum (S.image (p x)) (fun _ _ => abs_nonneg _) hs.abs
    rwa [Finset.sum_image (hp x).injOn] at h
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2)
  calc
    _ ≤ (∑ x ∈ S, ∑ y ∈ S, |K (y-x)| * (a x)^2) +
        (∑ x ∈ S, ∑ y ∈ S, |K (y-x)| * (a y)^2) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      have h := two_mul_le_add_sq |a x| |a y|
      rw [sq_abs, sq_abs] at h
      calc
        _ ≤ |2 * (a x * a y * K (y-x))| := le_abs_self _
        _ = |K (y-x)| * (2 * |a x| * |a y|) := by
          simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          ring
        _ ≤ _ := by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ ≤ _ := by
      rw [two_mul]
      refine add_le_add (hsum (fun x y => y-x) (fun _ => sub_left_injective)) ?_
      rw [Finset.sum_comm]
      exact hsum (fun x y => x-y) (fun _ => sub_right_injective)

theorem finite_scalar_second (ht : IsTranslationInvariant ν) (hs : Summable (truncated ν))
    (S : Finset Site) (a : Site → ℝ) :
    (∫ σ, (∑ x ∈ S, a x * ((σ x).val 0 - magnetization ν 0)) ^ 2 ∂ν.toMeasure) ≤
      (∑' z, |truncated ν z|) * ∑ x ∈ S, (a x)^2 := by
  let X (x : Site) (σ : SpinConfiguration 1) := a x * ((σ x).val 0 - magnetization ν 0)
  have hc (x) : Continuous (X x) :=
    continuous_const.mul ((siteProbe x).continuous.sub continuous_const)
  have hi (x y) : Integrable (fun σ => X x σ * X y σ) ν.toMeasure :=
    ((hc x).mul (hc y)).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine le_trans (le_of_eq ?_) (finite_convolution_le hs S a)
  change (∫ σ, (∑ x ∈ S, X x σ)^2 ∂ν.toMeasure) = _
  simp only [sq, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum S (fun x _ => integrable_finsetSum S fun y _ => hi y x)]
  apply Finset.sum_congr rfl
  intro x _
  rw [integral_finsetSum S (fun y _ => hi y x)]
  apply Finset.sum_congr rfl
  intro y _
  rw [truncated_eq_integral ht, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with σ
  unfold X
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
