module

public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Periodic.Result

/-! The density of a fixed finite window of the stationary chain,
relative to independent layers with the vacuum marginal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment

open MeasureTheory Filter
open Shape (widths)
open Angular (gap step)
open Direction (layerMean)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ A : ℝ} {j k : ℕ}

def density (β : ℝ) (m : ℕ) (s : Fin (m+1) → Layer N L) :=
  ∏ i : Fin m, Stationary.P N L β 1 (s i.castSucc) (s i.succ)

def path (β : ℝ) (m : ℕ) (F : (Fin (m+1) → Layer N L) → ℝ) :=
  ∫ s, F s * density β m s ∂Measure.pi fun _ : Fin (m+1) => Stationary.law N L β

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment
end
