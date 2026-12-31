module

public import ONModel3D.StatisticalMechanics.Cylinder.Parts.Input
public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Estimate

/-! The sign tail controls every transverse component of the
conditional rotation on a common finite torus. The bound is independent
of the aspect ratio, field direction index and number of sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Parts

open Conditional

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
    {N : ℕ+} {β h K : ℝ} {p : Site →+ T}

def cost (β K : ℝ) := price β K (secondCost β K)

theorem cost_nonneg (β K : ℝ) : 0 ≤ cost β K := price_nonneg ..

theorem input (hβ : 0 ≤ β) (hh : |h| ≤ 1)
    (ht : Tail (Ghost.law N β p h) (Sign.action β p h) K) :
    ∀ c : Fin N, c ≠ 0 → ∃ C D, Blocks.Input β p h c (f β p h c) C D (cost β K) := by
  obtain ⟨a,ha⟩ := ht.budget
  exact fun c hc => ⟨C β p h,D β p h c,input_of_bound ha hβ hh hc (ha.bound_D hβ hh c)⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Parts
end
