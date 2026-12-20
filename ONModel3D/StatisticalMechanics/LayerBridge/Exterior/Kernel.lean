module

public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Joint

/-! When the boundary is a genuine spin configuration the inner update
may reach the boundary of the larger box, os/vector/surface.md, lines 98–105. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Exterior

open Filter
open scoped Topology

open MeasureTheory ProbabilityTheory LayerBridge.Surface
open scoped ENNReal

variable {N : ℕ+} {β : ℝ} {B Ω : Finset Site}
    {μ ν : ProbabilityMeasure (SpinConfiguration N)}

theorem updates_kernel (β : ℝ) (h : B ⊆ Ω) (σ : SpinConfiguration N) :
    Updates β B (updateLaw β Ω σ) := by
  apply updates_iff.mpr
  intro F
  let G : C(SpinConfiguration N,ℝ) := ⟨_,continuous_resample β B F⟩
  exact (integral_updateLaw β Ω σ F).trans ((integral_resample_of_subset β h σ F).trans
    (integral_updateLaw β Ω σ G).symm)

theorem region_kernel (β : ℝ) (Ω : Finset Site) (σ : SpinConfiguration N) :
    InRegion β Ω (updateLaw β Ω σ) :=
  fun _ hd => updates_kernel β hd σ

theorem continuous_log_ratio (β : ℝ) (Ω B : Finset Site)
    (μ : ProbabilityMeasure (SpinConfiguration N)) :
    Continuous (fun z => Real.log (ratio β Ω B μ z)) :=
  (continuous_ratio β Ω B μ).log fun z => (ratio_pos β Ω B μ z).ne'

theorem log_ratio (β : ℝ) (Ω B : Finset Site)
    (μ : ProbabilityMeasure (SpinConfiguration N)) (σ : SpinConfiguration N) :
    (∫ τ, Real.log (ratio β Ω B μ (σ,read B τ)) ∂(updateLaw β Ω σ).toMeasure) =
      Lateral.entropy β B (updateLaw β Ω σ) μ := by
  simp only [ratio,Real.log_div (windowDensity_pos _ _ _).ne' (windowDensity_pos _ _ _).ne']
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Exterior
end
