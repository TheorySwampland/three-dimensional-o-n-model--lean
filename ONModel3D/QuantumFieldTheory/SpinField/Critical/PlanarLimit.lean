module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.PlanarState
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.AxisWick
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.JointOS

/-! Unconditional joint extraction for two components. The planar
critical point, the pure law and the common field unit do not depend
on the prescribed sequence of lattice spacings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter StatisticalMechanics.PhaseDiagram
open QFTInfra.OsterwalderSchraderAxiom
open scoped Topology

theorem planar_opposite : OppositeAxes XY.criticalState.val 0 1 := by
  have hb := phase_diagram_two.1
  have hu := uniqueIsotropic_two hb
  have ht := hu.tendsto_torus (l := atTop) (p := dyadicProjection)
    (tendsto_const_nhds (x := criticalBeta 2)) eventually_injOn_dyadic
  obtain ⟨hstationary,hg,_⟩ := isotropicState_spec 2 (criticalBeta 2)
  rw [XY.critical_stationary_unique hstationary hg] at ht
  exact oppositeAxes_of_tendsto ht (Eventually.of_forall fun _ => planar_torus_opposite hb.le _)

theorem planar_pressure : HasComponentPressure XY.criticalState.val :=
  planar_opposite.pressure (by decide) planar_critical_input.1 planar_critical_input.2.1

/-- In the planar model any vanishing mesh has a common subsequence
with all the labelled correlations and all signed-window variances.
The only further rotation input for the joint OS conclusion is on
compact configurations off the coincidence locus. -/
theorem exists_planar_joint_subseq :
    ∃ (z : Spacing → Spacing) (F : Spacing → SpinConfiguration 2 → Field 2),
      IsCriticalSpinState XY.criticalState.val ∧ IsLatticeField z F ∧
      ∀ a : ℕ → Spacing, Vanishing a →
        ∃ (k : ℕ → ℕ) (μ : FieldLaw 2) (M : MomentFamily 2),
          StrictMono k ∧ Vanishing (a ∘ k) ∧
          HasFieldLimit atTop (fun j => XY.criticalState.val.map (F ((a ∘ k) j))) μ ∧
          IsNondegenerate μ ∧ RepresentsMoments μ M ∧
          JointConvergence XY.criticalState.val (a ∘ k) M jointFilter ∧
          JointReflectionPositive M ∧ (SeparatedRotations M → IsOSMultiplet M) := by
  obtain ⟨hν,hp,hr⟩ := planar_critical_input
  let z := varianceUnit XY.criticalState.val hp.twoPoint_nonneg
  have hF := isLatticeField (N := 2) z
  refine ⟨z,latticeField z,hν,hF,fun a ha => ?_⟩
  obtain ⟨k,μ,M,hk,hv,hl,hd,hm,h,hpos⟩ :=
    exists_joint_nondegenerate_subseq hν hp planar_pressure hr hF a ha
  exact ⟨k,μ,M,hk,hv,hl,hd,hm,h,hpos,
    h.os_of_separated hr hν.symmetric hp planar_pressure hv hm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
