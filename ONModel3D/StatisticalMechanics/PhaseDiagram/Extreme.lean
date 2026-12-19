module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Conditioning
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Existence of translation-ergodic maximizers. We embed spin laws by their
expectations in a product of real lines and use compactness of the maximizing
face. This step does not assume a classification of Gibbs measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

open scoped NNReal

variable {N : ℕ+} {β : ℝ} {ν μ ρ : ProbabilityMeasure (SpinConfiguration N)}

/-- All expectations, viewed as coordinates in a locally convex vector space. -/
def readings (ν : ProbabilityMeasure (SpinConfiguration N)) (F : C(SpinConfiguration N, ℝ)) : ℝ :=
  ∫ σ, F σ ∂ν.toMeasure

theorem continuous_readings (N : ℕ+) : Continuous (readings (N := N)) :=
  continuous_pi fun F => ProbabilityMeasure.continuous_integral_continuousMap F

theorem readings_injective (N : ℕ+) : Function.Injective (readings (N := N)) :=
  fun _ _ h => ext_of_observe fun _ F => congrFun h (observe F)

theorem readings_add {a b : ℝ≥0} (he : a • μ.toMeasure + b • ρ.toMeasure = ν.toMeasure) :
    (a : ℝ) • readings μ + (b : ℝ) • readings ρ = readings ν := by
  funext F
  simp only [Pi.add_apply, Pi.smul_apply, readings, ← he]
  rw [integral_add_measure
    (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)),
    integral_smul_nnreal_measure, integral_smul_nnreal_measure, NNReal.smul_def, NNReal.smul_def]

theorem readings_openSegment (h : ν.toMeasure ∈ openSegment ℝ≥0 μ.toMeasure ρ.toMeasure) :
    readings ν ∈ openSegment ℝ (readings μ) (readings ρ) := by
  obtain ⟨a,b,ha,hb,hs,he⟩ := h
  exact ⟨a,b,NNReal.coe_pos.mpr ha,NNReal.coe_pos.mpr hb,
    by rw [← NNReal.coe_add, hs, NNReal.coe_one], readings_add he⟩

/-- Any nonempty compact collection of spin laws contains a law extreme
against decompositions whose two endpoints belong to that collection. -/
theorem exists_extreme_law {K : Set (ProbabilityMeasure (SpinConfiguration N))}
    (hc : IsCompact K) (hne : K.Nonempty) :
    ∃ ν ∈ K, ∀ μ ∈ K, ∀ ρ ∈ K,
      ν.toMeasure ∈ openSegment ℝ≥0 μ.toMeasure ρ.toMeasure → μ = ν := by
  obtain ⟨x,hx⟩ := (hc.image (continuous_readings N)).extremePoints_nonempty
    (hne.image readings)
  obtain ⟨ν,hν,rfl⟩ := hx.1
  refine ⟨ν,hν,fun μ hμ ρ hρ he => readings_injective N ?_⟩
  exact hx.2 ⟨μ,hμ,rfl⟩ ⟨ρ,hρ,rfl⟩ (readings_openSegment he)

private theorem eq_of_max_segment (F : C(SpinConfiguration N, ℝ))
    (ha : readings μ F ≤ readings ν F) (hb : readings ρ F ≤ readings ν F)
    (hs : ν.toMeasure ∈ openSegment ℝ≥0 μ.toMeasure ρ.toMeasure) :
    readings μ F = readings ν F := by
  obtain ⟨a,b,ha',hb',hs',he⟩ := readings_openSegment hs
  have h := congrFun he F
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
  refine ha.antisymm (le_of_not_gt fun hlt => ?_)
  have hl := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt ha')
    (mul_le_mul_of_nonneg_left hb hb'.le)
  rw [h, ← add_mul, hs', one_mul] at hl
  exact lt_irrefl _ hl

/-- Any continuous observation can be maximized by an ergodic Gibbs law. -/
theorem exists_ergodic_max (β : ℝ) (F : C(SpinConfiguration N, ℝ)) :
    ∃ ν : ProbabilityMeasure (SpinConfiguration N), IsErgodicGibbsState β ν ∧
      ∀ μ : ProbabilityMeasure (SpinConfiguration N), IsTranslationInvariant μ →
        IsGibbsState β μ → readings μ F ≤ readings ν F := by
  let K := {ν : ProbabilityMeasure (SpinConfiguration N) |
    IsTranslationInvariant ν ∧ IsGibbsState β ν}
  have hc : IsCompact K := isCompact_stationary_gibbs N β
  have hf : Continuous fun μ : ProbabilityMeasure (SpinConfiguration N) => readings μ F :=
    ProbabilityMeasure.continuous_integral_continuousMap F
  obtain ⟨τ,hτ,hm⟩ := hc.exists_isMaxOn (exists_translationInvariant_gibbs N β) hf.continuousOn
  have hc' := hc.inter_right (isClosed_eq hf (continuous_const (y := readings τ F)))
  obtain ⟨ν,⟨⟨ht,hg⟩,he⟩,hex⟩ := exists_extreme_law hc' ⟨τ,hτ,rfl⟩
  have he' : readings ν F = readings τ F := he
  have hmax (μ) (hμ : IsTranslationInvariant μ) (gμ : IsGibbsState β μ) :
      readings μ F ≤ readings ν F := (hm ⟨hμ,gμ⟩).trans_eq he'.symm
  refine ⟨ν,ergodic_of_stationary_extreme ht hg ?_,hmax⟩
  intro μ ρ hμ gμ hρ gρ hs
  have ha := hmax μ hμ gμ
  have hb := hmax ρ hρ gρ
  exact hex μ ⟨⟨hμ,gμ⟩,(eq_of_max_segment F ha hb hs).trans he'⟩ ρ
    ⟨⟨hρ,gρ⟩,(eq_of_max_segment F hb ha (by rwa [openSegment_symm])).trans he'⟩ hs

theorem exists_ergodic_gibbs (N : ℕ+) (β : ℝ) :
    ∃ ν : ProbabilityMeasure (SpinConfiguration N), IsErgodicGibbsState β ν := by
  obtain ⟨ν,hν,_⟩ := exists_ergodic_max (N := N) β 0
  exact ⟨ν,hν⟩

/-- Support functional in spin space. -/
def directionTest (v : SpinSpace N) : C(SpinConfiguration N, ℝ) :=
  ⟨fun σ => ⟪v,(σ 0).val⟫_ℝ, continuous_const.inner (continuous_spin N 0)⟩

theorem readings_directionTest (ν : ProbabilityMeasure (SpinConfiguration N)) (v : SpinSpace N) :
    readings ν (directionTest v) = ⟪v,magnetization ν⟫_ℝ :=
  (innerSL ℝ v).integral_comp_comm (integrable_spin ν 0)

/-- Every attainable maximal vector is attained by a translation-ergodic state
with that very vector, including at zero radius. -/
theorem exists_ergodic_of_max (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    (hm : ‖magnetization ν‖ = spontaneousMagnetization N β) :
    ∃ μ : ProbabilityMeasure (SpinConfiguration N),
      IsErgodicGibbsState β μ ∧ magnetization μ = magnetization ν := by
  obtain ⟨μ,hμ,hmax⟩ := exists_ergodic_max β (directionTest (magnetization ν))
  have h := hmax ν ht hg
  rw [readings_directionTest, readings_directionTest, real_inner_self_eq_norm_sq] at h
  have hl := norm_magnetization_le hμ.2.1 hμ.1
  rw [← hm] at hl
  refine ⟨μ,hμ,Eq.symm (sub_eq_zero.mp (norm_eq_zero.mp ?_))⟩
  apply sq_eq_zero_iff.mp
  apply le_antisymm _ (sq_nonneg _)
  rw [norm_sub_sq_real]
  linarith only [h,pow_le_pow_left₀ (norm_nonneg _) hl 2]

theorem exists_ergodic_maximizer (N : ℕ+) (β : ℝ) :
    ∃ ν : ProbabilityMeasure (SpinConfiguration N),
      IsErgodicGibbsState β ν ∧ ‖magnetization ν‖ = spontaneousMagnetization N β := by
  obtain ⟨ν,ht,hg,hm⟩ := exists_maximizer N β
  obtain ⟨μ,hμ,he⟩ := exists_ergodic_of_max ht hg hm
  exact ⟨μ,hμ,by rw [he, hm]⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
