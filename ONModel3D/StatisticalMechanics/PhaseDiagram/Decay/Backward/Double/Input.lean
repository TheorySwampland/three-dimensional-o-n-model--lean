module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Window

/-! Combinations of double labels and of squares of translates of one smoothing window, the
inner observables of the independence of two double labels, replica/reserve.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double

open MeasureTheory
open Duration (window)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate

variable {N : ℕ+}

/-- A combination of double labels and of squares of translates of one smoothing window. -/
def charged (i j : Fin N) (B : Finset Site) (α β : Site → ℂ) (φ : Duration.Window)
    (σ : SpinConfiguration N) : ℂ :=
  ∑ x ∈ B, (α x * coord i j (σ x) ^ 2 + β x * window i j (Ratio.Trace.slide x φ) σ ^ 2)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double
end
