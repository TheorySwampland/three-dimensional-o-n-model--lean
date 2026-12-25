module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange.Merge
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling.Result

/-! The exchange of one plane for six planes, the target `ExchangeBound` of
Moderate/Statement.lean, research/critical-state/work/moderate.md, section 7. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange

open MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange)
open Large.Plane
open scoped ComplexConjugate

/-- The bound for a larger degree implies the bound for a smaller one. -/
theorem exchangeBound_anti {N : ℕ+} {D D' : ℝ} (h : D ≤ D') (hE : ExchangeBound N D') :
    ExchangeBound N D := fun p hp => by
  obtain ⟨C,hC,hE⟩ := hE p hp
  exact ⟨C,hC,fun I E _ _ _ u v J huv hJ hD => hE I E u v J huv hJ fun i => (hD i).trans h⟩

/-- Rotations of six orthogonal planes by a large multiple of a table gain at least six
times the rotation of one plane by the table. -/
theorem exchangeBound {N : ℕ+} (D : ℝ) : ExchangeBound N D :=
  exchangeBound_anti (le_max_left D 0)
    (exchangeBound_of_transfer (le_max_right D 0) (Coupling.transfer one_pos))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange
end
