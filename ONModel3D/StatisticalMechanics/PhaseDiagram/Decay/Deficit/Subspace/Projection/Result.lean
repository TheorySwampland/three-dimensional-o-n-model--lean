module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Projection.Layer
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Projection.Shift

/-! A common constant for the low polynomial projections, their orthonormal
coordinates on each layer and the common shifts in slow/exchange.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset

/-- Polynomial projections and the symmetric translation weights exist uniformly
over all origins, cell sides and complete finite unions of cells. -/
theorem projection : Projection := by
  intro k hk K
  let s := ∑ m ∈ Icc (-(K:ℤ)) K, |Projection.weight K m|
  exact ⟨max 1 (max (Projection.cost k) s),le_max_left _ _,
    Projection.resolution hk ((le_max_left _ _).trans (le_max_right _ _)),
    Projection.weight K,Projection.shift ((le_max_right _ _).trans (le_max_right _ _))⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
