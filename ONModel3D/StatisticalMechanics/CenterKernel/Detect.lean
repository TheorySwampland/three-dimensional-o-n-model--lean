module

public import ONModel3D.StatisticalMechanics.CenterKernel.Window
import ONModel3D.StatisticalMechanics.Prism.Stationary

/-! Detect failure of stationarity on a fixed pair of adjacent windows,
center-plane/record.md, lines 70–79. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

open Filter MeasureTheory Prism

variable {N : ℕ+} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}

theorem exists_offset (hβ : 0 < β) {ω : ℕ → SpinConfiguration N}
    (hc : MapClusterPt μ atTop (fun L => volumeLaw β (box L) 0 (ω L)))
    (hn : ¬ IsTranslationInvariant μ) (k : Fin 3) :
    ∃ S : Finset Site, (∀ y ∈ S, y k = 0) ∧ ∃ F G : C(Pattern N S,ℝ), offset k F G μ ≠ 0 := by
  by_contra h
  refine hn (stationary_of_free_step hc
    (translate_eq_of_center hβ (gibbs_of_centered_cube hc) k ?_))
  intro S hS F G
  have hz : offset k F G μ = 0 := by
    by_contra hne
    exact h ⟨S, hS, F, G, hne⟩
  simpa only [offset, pair_apply, neg_add_cancel, zero_add, Pi.single_zero, sub_eq_zero] using hz

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
end
