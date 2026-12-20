module

public import ONModel3D.StatisticalMechanics.CenterPlane.Balance
public import ONModel3D.StatisticalMechanics.CenterPlane.Triangle

/-! The two exterior vectors in center-plane/diamond.md, lines 70–79.
At an interior diagonal vertex only the two forward steps in the plane
survive in the tangential balance. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
    {k l : Fin 3} {a : Site} {r i : ℕ}

theorem diagonal_span (hg : IsGibbsState β μ) (hs : IsGibbsState β ν) (hβ : 0 < β)
    (hkl : k ≠ l) (hak : a k = 0) (hal : a l = 0)
    (ha : AgreesOn μ.toMeasure ν.toMeasure (triangle k l a r : Set Site))
    (σ : SpinConfiguration N) (hi : 0 < i) (hir : i < r) :
    let D := triangle k l a r
    let v : Pattern N D := fun y => σ y.val
    let L := pinCLM β ν D v - pinCLM β μ D v
    vector L (across k l a r (i-1)) + vector L (across k l a r i) ∈
      ℝ ∙ (σ (vertex k l a r i)).val := by
  intro D v L
  let x := vertex k l a r i
  have hx : x ∈ D := vertex_mem hkl hak hal hir.le
  have ho := vertex_outside hkl hak hal hi hir
  apply tangent_mem_span
  intro u hu
  have hz : L (neighborProbe N x u) = 0 := neighbor_tangent hg hs ha hβ hx v hu
  have he : neighborProbe N x u =
      ∑ t : Fin 3, (siteProbe N (x + Pi.single t 1) u + siteProbe N (x - Pi.single t 1) u) := by
    rw [neighborProbe, ← ContinuousLinearMap.apply_apply, map_sum]
    simp only [ContinuousLinearMap.apply_apply, add_apply]
  have hm (t : Fin 3) : L (siteProbe N (x - Pi.single t 1) u) = 0 :=
    pin_site_zero hg hs ha (ho t).1 v u
  rw [he, map_sum] at hz
  simp only [map_add, hm, add_zero] at hz
  have ht := Finset.sum_subset (Finset.subset_univ ({l, k} : Finset (Fin 3)))
    (f := fun t => L (siteProbe N (x + Pi.single t 1) u)) (by
      intro t _ ht
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
      exact pin_site_zero hg hs ha ((ho t).2.1.mpr ⟨ht.2, ht.1⟩) v u)
  rw [Finset.sum_pair hkl.symm] at ht
  rw [inner_add_right, inner_vector, inner_vector, across_prev _ _ _ _ hi]
  exact ht.trans hz

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
end
