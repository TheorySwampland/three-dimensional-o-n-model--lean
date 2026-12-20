module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.BulkPressure
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ChargeInput
public import ONModel3D.StatisticalMechanics.PhaseDiagram.LowTemperature

/-! Approach the prescribed infimum by ordered temperatures. The cut
test involves finitely many correlations, so it passes to a common
isotropic limit without a monotonicity assumption on the ordered set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

def DyadicPairBound (i j : Fin N) : Prop :=
  ∀ β : ℝ, 0 < β → ∀ᶠ k in atTop,
    Charge.HasPairBound (torusLaw N β (dyadicProjection k)) i j

theorem spinSymmetric_of_isotropic (h : IsIsotropic ν) : IsSpinSymmetric ν :=
  fun U => ⟨(rotateConfig U).measurable,congrArg ProbabilityMeasure.toMeasure (h U)⟩

namespace Cut

theorem bound_periodic {α : Type} {L : Filter α} [L.NeBot]
    {T : α → Type} [∀ k, AddCommGroup (T k)] [∀ k, Fintype (T k)]
    {π : ∀ k, Site →+ T k} {γ : α → ℝ} (h : i ≠ j) (hb : 0 ≤ β)
    (hν : IsTranslationInvariant ν) (hg : IsGibbsState β ν) (hs : IsSpinSymmetric ν)
    (hγ : ∀ᶠ k in L, 0 ≤ γ k)
    (ht : Tendsto (fun k => torusState N (γ k) (π k)) L (𝓝 ν))
    (hc : ∀ᶠ k in L, Charge.HasPairBound (torusLaw N (γ k) (π k)) i j) :
    Bound β ν := by
  have hp := positive_of_tendsto ht (hγ.mono fun k hk => positive_torus N hk (π k))
  have hf : FourBound ν i j := fourBound_of_tendsto ht
    ((hγ.and hc).mono fun _ hh => fourBound_of_period h hh.1 hh.2)
  exact hf.cut hν hg hs h hp hb

theorem ordered_state (h : i ≠ j) (hd : DyadicPairBound i j)
    (hb : 0 < β) (hm : 0 < spontaneousMagnetization N β) :
    ∃ ν : ProbabilityMeasure (SpinConfiguration N),
      IsTranslationInvariant ν ∧ IsGibbsState β ν ∧ IsIsotropic ν ∧
      (∀ r, 1 ≤ ratio β ν r) := by
  obtain ⟨μ,φ,hφ,ht,hu,hg,hs⟩ := exists_dyadic_limit (β := β) N
    (t := fun _ => β) tendsto_const_nhds
  have hc := hφ.tendsto_atTop.eventually (hd β hb)
  have hβ := Eventually.of_forall (f := atTop (α := ℕ)) (fun _ => hb.le)
  obtain ⟨hp,he,_⟩ := periodic_charge_bounds h hβ ht hc
  have hu' := bound_periodic h hb.le hu hg (spinSymmetric_of_isotropic hs) hβ ht hc
  have hn := not_summable_of_ordered hg hp.twoPoint_nonneg he hm
  exact ⟨μ,hu,hg,hs,fun _ => le_of_not_gt fun hr => hn (hu'.summable hb.le hr)⟩

theorem ordered_sequence (N : ℕ+) :
    ∃ γ : ℕ → ℝ, Tendsto γ atTop (𝓝 (criticalBeta N)) ∧
      ∀ k, 0 < γ k ∧ 0 < spontaneousMagnetization N (γ k) := by
  let O := {β : ℝ | 0 < β ∧ 0 < spontaneousMagnetization N β}
  have ho : O.Nonempty := exists_ordered N
  obtain ⟨γ,_,ht,hγ⟩ := exists_seq_tendsto_sInf ho ⟨0,fun _ h => h.1.le⟩
  rw [criticalBeta_eq_sInf]
  exact ⟨γ,ht,hγ⟩

theorem critical_ratio (h : i ≠ j) (hd : DyadicPairBound i j)
    (hu : UniqueIsotropic N (criticalBeta N)) (r : ℕ) :
    1 ≤ ratio (criticalBeta N) (isotropicState N (criticalBeta N)) r := by
  obtain ⟨γ,ht,hγ⟩ := ordered_sequence N
  choose μ hm using fun k => ordered_state h hd (hγ k).1 (hγ k).2
  have hv := hu.tendsto ht (u := μ)
    (Eventually.of_forall fun k => ⟨(hm k).1,(hm k).2.1,(hm k).2.2.1⟩)
  have hh := ((continuous_ratio N r).tendsto _).comp (ht.prodMk_nhds hv)
  exact ge_of_tendsto hh (Eventually.of_forall fun k => (hm k).2.2.2 r)

theorem critical_linear (h : i ≠ j) (hd : DyadicPairBound i j)
    (hu : UniqueIsotropic N (criticalBeta N)) (R : ℕ) :
    (N:ℝ) / (12 * Real.exp 2 * criticalBeta N) * R ≤
      susceptibility (isotropicState N (criticalBeta N)) R :=
  linear_lower (criticalBeta_pos N) (positive_isotropic hu (criticalBeta_pos N).le).twoPoint_nonneg
    (critical_ratio h hd hu) R

/-- At the prescribed threshold, isotropic uniqueness is needed only
in the case where the reference pressure forces zero magnetization. -/
theorem critical_not_summable (h : i ≠ j) (hd : DyadicPairBound i j)
    (hu : spontaneousMagnetization N (criticalBeta N) = 0 → UniqueIsotropic N (criticalBeta N))
    (ht : IsTranslationInvariant ν) (hg : IsGibbsState (criticalBeta N) ν)
    (ho : IsIsotropic ν) (hp : HasPositiveSpinMoments ν) (he : HasComponentPressure ν) :
    ¬ Summable (spinTwoPoint ν) := by
  intro hs
  have hi := hu (spontaneous_zero_of_summable hg hp.twoPoint_nonneg hs he)
  obtain ⟨r,hr⟩ := strict_ratio_of_summable (criticalBeta_pos N) hp.twoPoint_nonneg hs
  rw [hi.eq ht hg ho] at hr
  exact hr.not_ge (critical_ratio h hd hi r)

end Cut
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
