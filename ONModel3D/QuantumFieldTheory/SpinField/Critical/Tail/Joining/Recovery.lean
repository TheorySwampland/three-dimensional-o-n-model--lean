module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Joining.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Joining.Pairing

/-! Recovery of continuous expectations from the exterior tail,
continuity/resample.md. The limsup over boxes chooses a common raw
tail representative, as in UniqueCFT.Entropy.Kosaki.GermSigma. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Joining

open MeasureTheory Filter StatisticalMechanics
open Set

variable {N : ℕ+} {μ ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

theorem outside_eq {Λ : Finset Site} {g : SpinConfiguration N → ℝ}
    (hg : Measurable[outside N Λ] g) {σ τ : SpinConfiguration N}
    (h : ∀ x ∉ Λ, σ x = τ x) : g σ = g τ := by
  have he : MeasurableSet[outside N Λ] (g ⁻¹' {g τ}) := hg (measurableSet_singleton _)
  exact (he.2 σ τ h).mpr rfl

theorem exterior_version {f : SpinConfiguration N → ℝ}
    (hf : ∀ r : ℕ, AEStronglyMeasurable[outside N (box r)] f μ.toMeasure) :
    AEStronglyMeasurable[exterior N] f μ.toMeasure := by
  let g (r : ℕ) := (hf r).mk f
  let G (σ : SpinConfiguration N) := limsup (fun r => g r σ) atTop
  have hm (r : ℕ) : Measurable[outside N (box r)] (g r) := (hf r).stronglyMeasurable_mk.measurable
  have hG : Measurable G :=
    Measurable.limsup (fun r => (hm r).mono (outside_le _ _) le_rfl)
  have he : Measurable[exterior N] G := by
    intro E hE
    refine ⟨hG hE,fun Λ σ τ h => ?_⟩
    have hEq : G σ = G τ := by
      apply limsup_congr
      filter_upwards [eventually_subset_box Λ] with r hr
      exact outside_eq (hm r) (fun x hx => h x (mt (@hr x) hx))
    simp only [mem_preimage,hEq]
  refine ⟨G,he.stronglyMeasurable,?_⟩
  filter_upwards [ae_all_iff.mpr fun r => (hf r).ae_eq_mk] with σ hσ
  change f σ = limsup (fun r => g r σ) atTop
  rw [show (fun r => g r σ) = fun _ => f σ from funext fun r => (hσ r).symm,limsup_const]

theorem density_exterior (hg : IsGibbsState β μ) (hν : IsGibbsState β ν)
    (hac : ν.toMeasure ≪ μ.toMeasure) :
    AEStronglyMeasurable[exterior N] (density ν μ) μ.toMeasure :=
  exterior_version fun r => ⟨_,stronglyMeasurable_condExp,density_outside hg hν hac (box r)⟩

theorem integral_P (hg : IsGibbsState β μ) (hν : IsGibbsState β ν)
    (hac : ν.toMeasure ≪ μ.toMeasure) (F : C(SpinConfiguration N,ℝ)) :
    (∫ σ, F σ ∂ν.toMeasure) = ∫ σ, P μ F σ ∂ν.toMeasure := by
  have hprod := product_integrable (density_integrable ν μ) F
  have he := condExp_mul_of_aestronglyMeasurable_left (density_exterior hg hν hac) hprod
    (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
  rw [← density_integral hac F,← density_integral hac (P μ F)]
  exact (integral_condExp (exterior_le N)).symm.trans (integral_congr_ae he)

theorem integral_of_P_const (hg : IsGibbsState β μ) (hν : IsGibbsState β ν)
    (hac : ν.toMeasure ≪ μ.toMeasure) {F : C(SpinConfiguration N,ℝ)} {c : ℝ}
    (hc : P μ F =ᵐ[μ.toMeasure] fun _ => c) :
    (∫ σ, F σ ∂ν.toMeasure) = c := by
  rw [integral_P hg hν hac,integral_congr_ae (hc.filter_mono hac.ae_le)]
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Joining
end
