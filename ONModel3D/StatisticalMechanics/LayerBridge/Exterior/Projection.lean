module

public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Dirichlet
public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Divergence
public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Optimize

/-! The discrete gradient projection has norm at most one. Restrict
first to a torus where the initial vertices are faithfully represented,
os/vector/surface.md, lines 114–120. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Exterior

open Filter
open scoped Topology

open PhaseDiagram Infrared PolynomialField StatMech.FrontierA

theorem exists_gradient_source {k : ℕ} (E : Finset LatticeBond)
    (hi : Set.InjOn (dyadicProjection k) (E.image Prod.fst : Set Site))
    (w : LatticeBond → ℝ) :
    ∃ f : DyadicTorus k → ℝ, (∑ y, f y) = 0 ∧
      frequencyCost f ≤ (∑ e ∈ E, (w e)^2) ∧
      ∀ g : DyadicTorus k → ℝ, (∑ y, f y * g y) =
        ∑ e ∈ E, w e * (g (dyadicProjection k e.1) - g (dyadicProjection k (target e))) := by
  obtain ⟨f,hf,h⟩ := exists_divergence k E w
  refine ⟨f,hf,?_,h⟩
  obtain ⟨g,hg,he⟩ := exists_potential f hf
  rw [← he]
  refine dual_sq_le E _ w (sum_le_dirichlet E hi g) ?_
  rw [← h g,← hg,isingTorusDirichlet,torus_dirichlet_laplace]
  simp only [torusLaplace,Finset.sum_mul]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Exterior
end
