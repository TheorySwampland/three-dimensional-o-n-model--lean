module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.BondReading
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Dyadic

/-! The projected divergence of finitely many weighted oriented edges,
os/vector/surface.md, lines 107–120. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Exterior

open PhaseDiagram

theorem exists_divergence (k : ℕ) (E : Finset LatticeBond) (w : LatticeBond → ℝ) :
    ∃ f : DyadicTorus k → ℝ, (∑ y, f y) = 0 ∧
      ∀ g : DyadicTorus k → ℝ, (∑ y, f y * g y) =
        ∑ e ∈ E, w e * (g (dyadicProjection k e.1) - g (dyadicProjection k (target e))) := by
  let p := dyadicProjection k
  let f (y : DyadicTorus k) := ∑ e ∈ E,
    ((if p e.1 = y then w e else 0) - (if p (target e) = y then w e else 0))
  have h (g : DyadicTorus k → ℝ) : (∑ y, f y * g y) =
      ∑ e ∈ E, w e * (g (p e.1) - g (p (target e))) := by
    simp only [f, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp [sub_mul, ite_mul, Finset.sum_sub_distrib, mul_sub]
  exact ⟨f, by simpa using h (fun _ => 1), h⟩

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Exterior
