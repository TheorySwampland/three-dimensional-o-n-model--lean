module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Posterior.ApproximationBox
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Order

/-! The ordered plan of `centerstep/order.md` (2) for a continuous convex cost on a box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport

open MeasureTheory Set

variable {ι : Type*} [Fintype ι] {a d : ι → ℝ} {p q : (ι → ℝ) → ℝ}
  {μ ν : Measure (ι → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {c : ℝ → ℝ}

theorem smooth_order (ι : Type*) [Fintype ι] : SmoothOrder ι := by
  intro a b p q μ ν _ _ c H π hπ hp hq h hc hb hs
  exact hπ.ordered hp hq h hc hb hs

/-- The lattice condition gives an ordered optimizer even when the cost has
flat pieces or corners. -/
theorem exists_ordered (hp : HasDensity (Icc a d) p μ) (hq : HasDensity (Icc a d) q ν)
    (h : Cross (Icc a d) p q) (hc : ConvexOn ℝ univ c) :
    ∃ π, IsOptimal μ ν (cost c) π ∧ ∀ᵐ z ∂π, z.2 ≤ z.1 :=
  exists_ordered_of_smooth (smooth_order ι) hp hq h hc

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport
end
