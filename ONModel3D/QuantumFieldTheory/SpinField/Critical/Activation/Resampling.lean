module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Determination
public import ONModel3D.StatisticalMechanics.Translation

/-! Transfer a spatial mean of conditional errors to a dominated
Gibbs component, as in continuity/resample.md (3). Pull the component
back by each translation. This preserves its domination constant and
allows the same unshifted mean at every site without assuming that
the component itself is stationary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped ENNReal NNReal Topology

variable {N : ℕ+} {i j : Fin N}

variable {μ μ' ν ν' : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ} {C D : ℝ≥0}

def shifted (a : Site) (F : C(SpinConfiguration N, ℝ)) : C(SpinConfiguration N, ℝ) :=
  F.comp ⟨_,continuous_shift a⟩

theorem translate_le (ht : IsTranslationInvariant μ) (h : μ'.toMeasure ≤ C • μ.toMeasure)
    (a : Site) : (translate a μ').toMeasure ≤ C • μ.toMeasure := by
  have hh := Measure.map_mono h (continuous_shift a).measurable
  rw [Measure.map_smul C (continuous_shift a).measurable.aemeasurable,
    show μ.toMeasure.map (shift a) = μ.toMeasure from (ht a).map_eq] at hh
  exact hh

theorem integral_back (h : IsGibbsState β μ') (Λ : Finset Site) (a : Site)
    (F : C(SpinConfiguration N, ℝ)) :
    (∫ σ, F σ ∂μ'.toMeasure) =
      ∫ σ, resample β Λ (shifted a F) σ ∂(translate (-a) μ').toMeasure := by
  have hi : Integrable (shifted a F) (translate (-a) μ').toMeasure :=
    (shifted a F).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hh := integral_update_of_gibbs (gibbs_translate h (-a)) Λ hi
  simp only [integral_updateLaw] at hh
  rw [← hh,integral_translate _ _ (shifted a F).continuous]
  have he (σ : SpinConfiguration N) : shift a (shift (-a) σ) = σ := by
    funext x
    simp [shift]
  simp only [shifted,ContinuousMap.comp_apply,ContinuousMap.coe_mk,he]

def localError (β : ℝ) (Λ : Finset Site) (F : C(SpinConfiguration N, ℝ)) (α : ℝ)
    (μ : ProbabilityMeasure (SpinConfiguration N)) (a : Site) : ℝ :=
  ∫ σ, |resample β Λ (shifted a F) σ - α| ∂μ.toMeasure

theorem le_localError (ht : IsTranslationInvariant μ) (h : μ'.toMeasure ≤ C • μ.toMeasure)
    (hg : IsGibbsState β μ') (Λ : Finset Site) (F : C(SpinConfiguration N, ℝ)) (α : ℝ)
    (a : Site) : |(∫ σ, F σ ∂μ'.toMeasure) - α| ≤ C * localError β Λ F α μ a := by
  let G := resample β Λ (shifted a F)
  have hc : Continuous G := continuous_resample _ _ _
  let ρ := (translate (-a) μ').toMeasure
  have he : (∫ σ, G σ - α ∂ρ) = (∫ σ, F σ ∂μ'.toMeasure) - α := by
    rw [integral_sub (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
      (integrable_const _),integral_back hg Λ a F]
    simp [G,ρ]
  rw [← he]
  refine abs_integral_le_integral_abs.trans ?_
  have hi : Integrable (fun σ => |G σ - α|) (C • μ.toMeasure) :=
    (hc.sub continuous_const).abs.integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (integral_mono_measure (translate_le ht h (-a))
    (.of_forall fun _ => abs_nonneg _) hi).trans ?_
  rw [integral_smul_nnreal_measure,NNReal.smul_def,smul_eq_mul]
  exact le_rfl

theorem le_meanError (ht : IsTranslationInvariant μ) (h : μ'.toMeasure ≤ C • μ.toMeasure)
    (hg : IsGibbsState β μ') (Λ : Finset Site) (F : C(SpinConfiguration N, ℝ)) (α : ℝ)
    {A : Finset Site} (ha : A.Nonempty) {ε : ℝ}
    (he : ∑ a ∈ A, localError β Λ F α μ a ≤ A.card * ε) :
    |(∫ σ, F σ ∂μ'.toMeasure) - α| ≤ C * ε := by
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < A.card by exact_mod_cast ha.card_pos)
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine (Finset.sum_le_sum fun a _ => le_localError ht h hg Λ F α a).trans ?_
  rw [← Finset.mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left he C.coe_nonneg

/-- A periodic reference value common to all stationary Gibbs laws, with
arbitrarily small mean absolute error among the interior translates. -/
def Stable (β : ℝ) (F : C(SpinConfiguration N, ℝ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (Λ A : Finset Site) (α : ℝ), A.Nonempty ∧
    ∀ μ : ProbabilityMeasure (SpinConfiguration N), IsTranslationInvariant μ →
      IsGibbsState β μ → ∑ a ∈ A, localError β Λ F α μ a ≤ A.card * ε

theorem Stable.eq {F : C(SpinConfiguration N, ℝ)} (hs : Stable β F)
    (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ)
    (ht' : IsTranslationInvariant ν) (hg' : IsGibbsState β ν)
    (hm : IsGibbsState β μ') (hn : IsGibbsState β ν')
    (hc : μ'.toMeasure ≤ C • μ.toMeasure) (hd : ν'.toMeasure ≤ D • ν.toMeasure) :
    (∫ σ, F σ ∂μ'.toMeasure) = ∫ σ, F σ ∂ν'.toMeasure := by
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  by_contra! h
  let d := |(∫ σ, F σ ∂μ'.toMeasure) - ∫ σ, F σ ∂ν'.toMeasure|
  have hp : 0 < d := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h)
  have hw : 0 < (C : ℝ) + D + 1 := by positivity
  let ε := d / ((C : ℝ) + D + 1)
  have he : 0 < ε := div_pos hp hw
  obtain ⟨Λ,A,α,ha,hb⟩ := hs ε he
  have h1 := le_meanError ht hc hm Λ F α ha (hb μ ht hg)
  have h2 := le_meanError ht' hd hn Λ F α ha (hb ν ht' hg')
  have h3 : d ≤ C * ε + D * ε := by
    refine (abs_sub_le _ α _).trans (add_le_add h1 ?_)
    rwa [abs_sub_comm]
  have hz : ε * ((C : ℝ) + D + 1) = d := div_mul_cancel₀ _ hw.ne'
  nlinarith

theorem map_pr_eq_of_stable
    (hs : ∀ (k : ℕ) (p : Fin k → Slot i j) (b : Fin k → Bool), Stable β (window p b))
    (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ)
    (ht' : IsTranslationInvariant ν) (hg' : IsGibbsState β ν)
    (hm : IsGibbsState β μ') (hn : IsGibbsState β ν')
    (hc : μ'.toMeasure ≤ C • μ.toMeasure) (hd : ν'.toMeasure ≤ D • ν.toMeasure) :
    μ'.toMeasure.map (pr i j) = ν'.toMeasure.map (pr i j) :=
  map_pr_eq fun k p b => (hs k p b).eq ht hg ht' hg' hm hn hc hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
end
