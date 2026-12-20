module

public import ONModel3D.StatisticalMechanics.FixedCenter.Comparison
public import ONModel3D.StatisticalMechanics.FixedCenter.Pin
public import ONModel3D.StatisticalMechanics.FixedCenter.BoundaryLimit

/-! Increasing the field outside an inner volume bounds the initial
expectation by its pinned value. In particular the aligned magnetization
decreases under enlargement, as in center-plane/twoblock.md, lines 26–32. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter

open Filter MeasureTheory PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

variable {N : ℕ+} {i j : Fin N} {A : Finset (Fin N)} {β : ℝ} {Λ Ω : Finset Site}

theorem integral_le_aligned (i : Fin N) (β b : ℝ) (h : neighborhood Λ ⊆ Ω)
    (F : C(SpinConfiguration N, ℝ))
    (hm : MonotoneOn (fun t : ℝ => ∫ η, F (fillRegion Ω (fun _ => poleSpin i) η)
      ∂(patternLaw β Ω (base b i)).toMeasure.tilted (fun η => t * exterior Λ Ω i η))
      (Set.Ici 0)) :
    (∫ τ, F τ ∂(volumeLaw β Ω (base b i) (fun _ => poleSpin i)).toMeasure) ≤
      ∫ τ, F τ ∂(aligned β i Λ).toMeasure := by
  rw [volumeLaw, ProbabilityMeasure.toMeasure_map, integral_map
    (continuous_fill Ω _).aemeasurable F.continuous.aestronglyMeasurable]
  refine le_of_tendsto_of_tendsto tendsto_const_nhds
    (tendsto_pin β i h (base b i) F) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have he : (fun η => (0 : ℝ) * exterior Λ Ω i η) = 0 := by
    funext η
    exact zero_mul _
  have hlo := hm (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (Set.mem_Ici.mpr ht) ht
  simpa only [he, tilted_zero] using hlo

theorem decreasing (D : Radial.Split A i j) (hβ : 0 ≤ β) : Decreasing β i := by
  intro Λ Ω h x hx
  have hxΩ : x ∈ Ω := h (subset_neighborhood Λ hx)
  let F : C(SpinConfiguration N, ℝ) := ⟨fun σ => (σ x).val i,
    (EuclideanSpace.proj i).continuous.comp (continuous_subtypeVal.comp (continuous_apply x))⟩
  have hm : MonotoneOn (fun t : ℝ => ∫ η, F (fillRegion Ω (fun _ => poleSpin i) η)
      ∂(patternLaw β Ω (base 1 i)).toMeasure.tilted (fun η => t * exterior Λ Ω i η))
      (Set.Ici 0) := by
    have hF (η : Pattern N Ω) : F (fillRegion Ω (fun _ => poleSpin i) η) =
        (η ⟨x, hxΩ⟩).val i := by
      change (fillRegion Ω (fun _ => poleSpin i) η x).val i = _
      rw [fillRegion, dite_eq_left hxΩ]
    simp_rw [hF]
    exact monotone_spin D hβ zero_le_one ⟨x, hxΩ⟩ (outside Λ Ω)
  have hb : base 1 i = fun _ => (poleSpin i).val := by
    funext y
    exact one_smul ℝ _
  have hle := integral_le_aligned i β 1 h F hm
  rw [hb] at hle
  have hc : Continuous (fun σ : SpinConfiguration N => (σ 0).val i) :=
    (EuclideanSpace.proj i).continuous.comp (continuous_subtypeVal.comp (continuous_apply 0))
  rw [magnetization_apply, magnetization_apply, integral_translate x _ hc, integral_translate x _ hc]
  simp only [shift, add_zero]
  exact hle

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter
end
