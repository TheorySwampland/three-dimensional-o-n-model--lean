module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.BondCurrent

/-!
# An oriented lattice chart in a finite graph

Only edges incident to the chart interior are prescribed.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period.Local


open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open MeasureTheory NonGaussian

variable {V E : Type}

/-- The chart includes one extra layer of vertices. It accounts for every
incoming and outgoing edge of a vertex in the prescribed cube. -/
structure Chart (u v : E → V) (φ : Site → V) (N : ℕ) : Prop where
  inj : Set.InjOn φ (↑(box (N+1)) : Set Site)
  edge : ∀ x ∈ box N, ∀ i : Fin 3, ∃! e : E, u e = φ x ∧ v e = φ (x + Pi.single i 1)
  outgoing : ∀ x ∈ box N, ∀ e : E, u e = φ x → ∃ i : Fin 3, v e = φ (x + Pi.single i 1)
  incoming : ∀ x ∈ box N, ∀ e : E, v e = φ x → ∃ i : Fin 3, u e = φ (x - Pi.single i 1)

/-- Positive oriented real current in the chart, including inverse temperature. -/
def lifted (φ : Site → V) (i : Fin 3) (x : Site) (σ : V → Circle) : ℝ :=
  -betaChi * XY.im (σ (φ x) / σ (φ (x + Pi.single i 1)))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period.Local
end
