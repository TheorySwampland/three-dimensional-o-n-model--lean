module

public import ONModel3D.StatisticalMechanics.Specification
public import ONModel3D.StatisticalMechanics.Window
public import ONModel3D.StatisticalMechanics.Translation

/-! Finite regions on which a law has the original DLR kernels,
os/vector/surface.md, lines 3–10. No assumptions are placed outside the region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open Filter
open scoped Topology

open MeasureTheory ProbabilityTheory

variable {N : ℕ+} {β : ℝ} {D Ω : Finset Site}
    {μ ν : ProbabilityMeasure (SpinConfiguration N)}

def Updates (β : ℝ) (D : Finset Site) (μ : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  specification N β D ∘ₘ μ.toMeasure = μ.toMeasure

def InRegion (β : ℝ) (Ω : Finset Site) (μ : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ D ⊆ Ω, Updates β D μ

theorem inRegion_of_gibbs (h : IsGibbsState β μ) (Ω : Finset Site) : InRegion β Ω μ :=
  fun D _ => (gibbs_iff_specification β μ).mp h D

theorem InRegion.mono (h : InRegion β Ω μ) (hd : D ⊆ Ω) : InRegion β D μ :=
  fun V hv => h V (hv.trans hd)

theorem Updates.integral (h : Updates β D μ)
    {F : SpinConfiguration N → ℝ} (hF : Integrable F μ.toMeasure) :
    (∫ τ, F τ ∂μ.toMeasure) =
      ∫ σ, ∫ τ, F τ ∂(updateLaw β D σ).toMeasure ∂μ.toMeasure := by
  unfold Updates at h
  have hi : Integrable F (specification N β D ∘ₘ μ.toMeasure) := h.symm ▸ hF
  simpa only [h] using integral_specification β D μ hi

theorem Updates.integrable (h : Updates β D μ)
    {F : SpinConfiguration N → ℝ} (hF : Integrable F μ.toMeasure) :
    Integrable (fun σ => ∫ τ, F τ ∂(updateLaw β D σ).toMeasure) μ.toMeasure := by
  unfold Updates at h
  have hi : Integrable F (specification N β D ∘ₘ μ.toMeasure) := h.symm ▸ hF
  rw [Measure.comp_eq_comp_const_apply] at hi
  exact hi.integral_comp

theorem updates_iff : Updates β D μ ↔ ∀ F : C(SpinConfiguration N,ℝ),
    (∫ σ, F σ ∂μ.toMeasure) = ∫ σ, resample β D F σ ∂μ.toMeasure := by
  constructor
  · intro h F
    simpa only [integral_updateLaw] using h.integral
      (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
  · intro h
    unfold Updates
    let ρ : ProbabilityMeasure (SpinConfiguration N) :=
      ⟨specification N β D ∘ₘ μ.toMeasure, inferInstance⟩
    suffices ρ = μ from congrArg ProbabilityMeasure.toMeasure this
    apply ext_of_observe
    intro S F
    have hi : Integrable (observe F) (specification N β D ∘ₘ μ.toMeasure) :=
      (observe F).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    refine (integral_specification β D μ hi).trans ?_
    simpa only [integral_updateLaw] using (h (observe F)).symm

theorem Updates.window (h : Updates β D μ) : ResamplesWindow β D μ :=
  fun F => updates_iff.mp h (observe F)

theorem InRegion.translate (h : InRegion β Ω μ) {a : Site} (hd : move a D ⊆ Ω) :
    InRegion β D (StatisticalMechanics.translate a μ) := by
  intro V hv
  apply updates_iff.mpr
  intro F
  rw [integral_translate a μ F.continuous, integral_translate a μ (continuous_resample β V F)]
  simp only [resample_shift]
  exact updates_iff.mp (h _ ((Finset.map_subset_map.mpr hv).trans hd))
    (F.comp ⟨_,continuous_shift a⟩)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
end
