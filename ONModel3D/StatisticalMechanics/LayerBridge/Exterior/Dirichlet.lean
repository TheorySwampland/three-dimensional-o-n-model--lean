module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.Inverse
public import ONModel3D.StatisticalMechanics.PhaseDiagram.BondReading

/-! Restricting the torus Dirichlet energy to a finite family of lattice
bonds with distinct projected origins, os/vector/surface.md, lines 107–120. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Exterior

open PhaseDiagram StatMech.FrontierA

theorem sum_le_dirichlet {k : ℕ} (E : Finset LatticeBond)
    (hi : Set.InjOn (dyadicProjection k) (E.image Prod.fst : Set Site))
    (g : DyadicTorus k → ℝ) :
    (∑ e ∈ E, (g (dyadicProjection k e.1) - g (dyadicProjection k (target e)))^2) ≤
      isingTorusDirichlet g := by
  let p (e : LatticeBond) := (dyadicProjection k e.1, e.2)
  let d (e : DyadicTorus k × Fin 3) := (g e.1 - g (e.1 + isingTorusStep e.2))^2
  have hp : Set.InjOn p (E : Set LatticeBond) := by
    intro e he f hf h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    exact Prod.ext (hi (Finset.mem_image_of_mem Prod.fst he)
      (Finset.mem_image_of_mem Prod.fst hf) h₁) h₂
  calc
    _ = ∑ e ∈ E.image p, d e := by
      rw [Finset.sum_image hp]
      simp only [p, d, target, map_add, dyadicProjection_step, isingTorusStep]
    _ ≤ ∑ e, d e := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => sq_nonneg _
    _ = isingTorusDirichlet g := by
      rw [Fintype.sum_prod_type]
      simp only [d, sq, isingTorusDirichlet, isingTorusDirichletBilinear]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Exterior
end
