module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Unit.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation.Hankel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Realization

/-! Keep the two wall readings and the original source on one underlying thermal row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving

open Critical Critical.Interaction MeasureTheory Filter QFTInfra.Foundation
open scoped Topology

open StatisticalMechanics StatisticalMechanics.PhaseDiagram

def beat (j : ℕ) : Spacing :=
  ⟨Correlation.tick j, (Correlation.tick_unit j).1⟩

structure Aligned (L : ℕ → Infrared.Row) (b : ℕ → Length.Band) (a : ℕ → Spacing)
    (u : ℕ → ℝ) : Prop where
  state : ∀ i, (L i).state = XY.freeState (b i)
  mesh : ∀ i, (a i).val⁻¹ = ((L i).n : ℝ) * u i
  large : Tendsto (fun i => (L i).n) atTop atTop

def source (L : ℕ → Infrared.Row) (G : ℝ → ℝ) (H : Dipole) (r z : ℕ → ℝ)
    (i : ℕ) : Observable := z i • (L i).probe G H (r i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving
end
