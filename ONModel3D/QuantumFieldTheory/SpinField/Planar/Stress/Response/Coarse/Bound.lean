module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Cell.Ward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Definition

/-! The report spacing is held fixed while the physical lattice spacing
vanishes. No uniform choice of the lattice threshold in the report
spacing is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Coarse

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology


variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {μ : FieldLaw 2} {U : Network} {A : ℝ}

/-- Accuracy of the actual tensor against one two-window magnetic
reading, with the lattice limit taken first. -/
def Bound (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (μ : FieldLaw 2) (U : Network) (A : ℝ) : Prop :=
  ∀ u : Test, ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop,
      |Cell.response ν z (Mesh.physical U (fun _ => h) A) n u - magneticReading μ u| ≤ C * h ^ ε

theorem Bound.tendsto (hb : Bound ν z μ U A) (L : ℝ → Test → ℝ)
    (hl : ∀ u, ∀ᶠ h in 𝓝[>] (0 : ℝ),
      Tendsto (fun n => Cell.response ν z (Mesh.physical U (fun _ => h) A) n u)
        atTop (𝓝 (L h u))) (u : Test) :
    Tendsto (fun h => L h u) (𝓝[>] (0 : ℝ)) (𝓝 (magneticReading μ u)) := by
  obtain ⟨C, ε, _, hε, he⟩ := hb u
  have hu : Tendsto (fun h : ℝ => h) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have ht := (hu.rpow_const (Or.inr hε.le)).const_mul C
  rw [Real.zero_rpow hε.ne', mul_zero] at ht
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  filter_upwards [he, hl u, ht.eventually_lt_const hδ] with h hh hh' hd
  rw [Real.dist_eq]
  exact (le_of_tendsto (hh'.sub_const _).abs hh).trans_lt hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Coarse
end
