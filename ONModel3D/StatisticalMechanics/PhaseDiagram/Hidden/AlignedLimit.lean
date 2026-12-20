module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Cluster
public import ONModel3D.StatisticalMechanics.Averaging

/-! Retain all eventual bounds of aligned updates through passage to a
stationary law. The projection and surface estimates then give a Gibbs
state by the same argument as in the aligned amplitude construction. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden

open Filter MeasureTheory
open scoped Topology
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Activation (pr continuous_pr)
open Amplitude

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}

def Retains (hij : i ≠ j) (β : ℝ) (μ ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ F : SpinConfiguration N → ℝ, Continuous F → ∀ a : ℝ,
    (∀ᶠ D : Finset Site in atTop, a ≤ ∫ σ, F σ ∂(alignedUpdate hij β D μ).toMeasure) →
    a ≤ ∫ σ, F σ ∂ν.toMeasure

variable {hij : i ≠ j}

theorem Retains.lower (h : Retains hij β μ ν) (F : SpinConfiguration N → ℝ)
    (hf : Continuous F) (a : ℝ)
    (ha : ∀ᶠ D : Finset Site in atTop, a ≤ ∫ σ, F σ ∂(alignedUpdate hij β D μ).toMeasure) :
    a ≤ ∫ σ, F σ ∂ν.toMeasure := h F hf a ha

theorem Retains.upper (h : Retains hij β μ ν) (F : SpinConfiguration N → ℝ)
    (hf : Continuous F) (a : ℝ)
    (ha : ∀ᶠ D : Finset Site in atTop, (∫ σ, F σ ∂(alignedUpdate hij β D μ).toMeasure) ≤ a) :
    (∫ σ, F σ ∂ν.toMeasure) ≤ a := by
  have he := h (fun σ => -F σ) hf.neg (-a) (by simpa only [integral_neg, neg_le_neg_iff] using ha)
  simpa only [integral_neg, neg_le_neg_iff] using he

theorem Retains.constraints (h : Retains hij β μ ν) (hg : IsGibbsState β μ) :
    AlignedConstraints i j β μ (lowerMean i j β μ) ν := by
  constructor
  · intro H
    have hc := H.continuous.comp (continuous_pr i j)
    exact le_antisymm (h.upper (fun σ => H (pr i j σ)) hc _
      (Eventually.of_forall fun D => (integral_aligned_pr hij β D μ H.continuous).le))
      (h (fun σ => H (pr i j σ)) hc _
        (Eventually.of_forall fun D => (integral_aligned_pr hij β D μ H.continuous).ge))
  · intro x
    apply h _ (AlignedConstraints.continuous_reading i x)
    filter_upwards [eventually_ge_atTop ({x} : Finset Site)] with D hD
    exact lowerMean_le_aligned hij β μ (Finset.singleton_subset_iff.mp hD)
  · intro r F hc hp hd
    apply h.upper F hc
    filter_upwards [eventually_ge_atTop (box (r+1))] with D hD
    exact alignedUpdate_surface hij hg r hD hc hp hd

theorem Retains.closed (hij : i ≠ j) (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration N)) :
    IsClosed {ν | Retains hij β μ ν} := by
  simp only [Retains, Set.ofPred_forall]
  exact isClosed_iInter fun F => isClosed_iInter fun hf =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le continuous_const
      (ProbabilityMeasure.continuous_integral_continuousMap (⟨F,hf⟩ : C(SpinConfiguration N,ℝ)))

theorem Retains.shift (h : Retains hij β μ ν) (ht : IsTranslationInvariant μ) (x : Site) :
    Retains hij β μ (translate x ν) := by
  intro F hf a ha
  rw [integral_translate x ν hf]
  refine h (fun σ => F (StatisticalMechanics.shift x σ)) (hf.comp (continuous_shift x)) a ?_
  filter_upwards [(Replacement.tendsto_move (-x)).eventually ha] with D hD
  rw [← integral_translate x _ hf, translate_aligned_inverse hij β ht]
  exact hD

theorem Retains.average {u : ℕ → ProbabilityMeasure (SpinConfiguration N)}
    (hu : ∀ n, Retains hij β μ (u n)) (n : ℕ) : Retains hij β μ (averageLaw u n) := by
  intro F hf a ha
  rw [integral_averageLaw u n hf, le_div_iff₀ (by positivity)]
  calc
    _ = ∑ _k ∈ Finset.range (n+1), a := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun k _ => hu k F hf a ha

theorem exists_retaining (hij : i ≠ j) (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ) :
    ∃ ν : ProbabilityMeasure (SpinConfiguration N), IsTranslationInvariant ν ∧
      IsGibbsState β ν ∧ ν.toMeasure.map (pr i j) = μ.toMeasure.map (pr i j) ∧
      Retains hij β μ ν := by
  obtain ⟨κ, φ, hφ, hu⟩ := CompactSpace.tendsto_subseq (fun n => alignedUpdate hij β (box n) μ)
  have hk : Retains hij β μ κ := by
    intro F hf a ha
    have hF := ProbabilityMeasure.continuous_integral_continuousMap (⟨F,hf⟩ : C(SpinConfiguration N,ℝ))
    exact ge_of_tendsto ((hF.tendsto κ).comp hu)
      ((Replacement.tendsto_box.comp hφ.tendsto_atTop).eventually ha)
  obtain ⟨ν, hν, hs⟩ := exists_translationInvariant_of_closed {ν | Retains hij β μ ν}
    ⟨κ, hk⟩ (Retains.closed hij β μ) (fun _ h x => Retains.shift h ht x)
    (fun _ h n => Retains.average h n)
  have hc := Retains.constraints hν hg
  exact ⟨ν, hs, hc.gibbs hs hg, hc.projected_eq, hν⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden
