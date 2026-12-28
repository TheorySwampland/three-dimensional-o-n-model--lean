module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Dominance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Dominated

/-! # Uniform control of the physical translation probes -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative tsupport_axisDerivative_subset)
open scoped Topology ContDiff
open QFTInfra.CFT NonGaussian


variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {K : Set (Point 2)}

/-- One rate and one moment bound apply to all three velocities, to the
two possible signs of the sample weights and to every positive width up
to one. The compact set of physical probe centers is kept fixed. -/
theorem controlled (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : HasFieldLimit atBot (law ν S z) μ) (hK : IsCompact K) :
    ∃ a B : ℝ, 0 < a ∧ 1 ≤ B ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ y ∈ K, Posterior.Controlled ν a B (t ^ 4 • signal z (mesh n) t y) ∧
        ∀ i : Fin 3, Posterior.Controlled ν a B (t ^ 4 • speed z (mesh n) t i y) := by
  obtain ⟨f, hf, hu⟩ := exists_dominating hK
  obtain ⟨C, _, hc⟩ := Smoothing.scalar_bounded hS hl 2 f
  refine ⟨_, _, Signal.rate_pos (2*C),
    (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ (2*C)), ?_⟩
  filter_upwards [mesh_vanishing.eventually (gt_mem_nhds one_pos)] with n hn t ht ht' y hy
  have hv := hu (mesh n) hn.le t ht ht' y hy
  refine ⟨controlled_of_dominated hν hS hf (hc n) _ y (pow_ne_zero 4 ht.ne')
    (fun x => (hv x).1), fun i => ?_⟩
  rw [speed, smul_neg, ← neg_smul]
  exact controlled_of_dominated hν hS hf (hc n) _ y (neg_ne_zero.mpr (pow_ne_zero 4 ht.ne'))
    (fun x => (hv x).2 i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe
end
