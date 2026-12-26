module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Cluster
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Regular

/-! A nondegenerate full limit is also a competing law on any
vanishing sequence. The magnetic estimates use its given unit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball

open Critical NonGaussian Collision Filter MeasureTheory
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}

theorem regular (h : Input ν S z μ Δ) : RegularLaw μ :=
  RegularLaw.of_limit (law_regular h.free h.raw z) h.limit

theorem law_ne_zero (hn : IsNondegenerate μ) : μ.toMeasure ≠ Measure.dirac (0 : Field 2) := by
  intro hz
  have hh := hn.2 0 plateau plateau_ne_zero
  rw [hz, integral_dirac] at hh
  simp at hh

theorem full (h : Input ν S z μ Δ) : HasFullLimit ν S :=
  ⟨z, μ, h.limit.1, law_ne_zero h.nondegenerate⟩

theorem competitor (hl : Tendsto (law ν S z) atBot (𝓝 μ)) (hn : IsNondegenerate μ) :
    IsCompetingLimit ν S μ := by
  obtain ⟨a,ha⟩ := (atBot : Filter Spacing).exists_seq_tendsto
  exact ⟨law_ne_zero hn, z, a, tendsto_spacing_zero.comp ha, hl.comp ha⟩

theorem competing (h : Input ν S z μ Δ) : IsCompetingLimit ν S μ :=
  competitor h.limit.1 h.nondegenerate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball
