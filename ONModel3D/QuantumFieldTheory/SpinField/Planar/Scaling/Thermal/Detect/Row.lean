module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Row
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Scalar

/-! The properties of a free row used in finite comparisons. They hold
at every temperature of the band with no bound on the correlation length. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect

open Critical MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

/-- A positive coupling below the critical one. -/
class Coupling (β : ℝ) : Prop where
  pos : 0 < β
  le : β ≤ betaChi

theorem coupling_pos (β : ℝ) [h : Coupling β] : 0 < β := h.pos

theorem coupling_le (β : ℝ) [h : Coupling β] : β ≤ betaChi := h.le

/-- The free state at one temperature of the band. It is determined by the temperature. -/
class Row (β : ℝ) (ν : outParam (ProbabilityMeasure (SpinConfiguration 2))) : Prop where
  band : β ∈ Set.Icc (betaChi / 2) betaChi
  state : ν = XY.freeState β

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem Row.of_band (b : Length.Band) : Row b (XY.freeState b) := ⟨b.property,rfl⟩

instance [h : Row β ν] : Coupling β := ⟨(Length.in_band h.band).1,h.band.2⟩

namespace Row

variable (hν : Row β ν)
include hν

theorem pos : 0 < β := (Length.in_band hν.band).1

theorem le : β ≤ betaChi := hν.band.2

theorem free : IsFreeBoundaryState β ν := hν.state ▸ XY.freeState_free hν.pos.le

theorem gibbs : IsGibbsState β ν := hν.state ▸ XY.freeState_gibbs β

theorem reflected : IsReflectionPositiveState ν.toMeasure := by
  rw [hν.state]
  exact (Length.input ⟨β,hν.band⟩).reflected

theorem integral_translate (x : Site) {X : SpinConfiguration 2 → ℝ} (hX : Measurable X) :
    (∫ σ, X (QFTInfra.Lattice.MaximalCorrelation.translate x σ) ∂ν.toMeasure) =
      ∫ σ, X σ ∂ν.toMeasure := by
  have hm := hν.reflected.stationary x
  have hi := integral_map hm.aemeasurable hX.aestronglyMeasurable
  rw [hm.map_eq] at hi
  exact hi.symm

end Row
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect
