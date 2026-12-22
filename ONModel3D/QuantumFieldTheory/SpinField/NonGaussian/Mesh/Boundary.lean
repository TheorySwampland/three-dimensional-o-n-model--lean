module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.Reconstruction
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Result

/-! The reflected spin estimates at the free susceptibility threshold.
The zero-magnetization hypothesis is taken at the actual temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh

open Critical MeasureTheory StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.Threshold (signed_input state_at_chi betaChi)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

/-- Periodic source bounds and reflection positivity for the same
stationary law at zero spontaneous magnetization. -/
theorem Input.of_zero (hN : 2 ≤ N.val) (hb : 0 < β)
    (hm : spontaneousMagnetization N β = 0)
    (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν) : Input ν := by
  obtain ⟨hr,hs,hp⟩ := signed_input hb hm ht hg
  obtain ⟨i,j,hij⟩ := distinct_axes hN
  obtain ⟨_,he,hc,_⟩ := (dyadicPairBound hij).isotropic hij hb (zeroPhase_all N β hb hm).1
  rw [← stationary_eq_isotropic_of_zero hb hm ht hg] at he hc
  exact ⟨hs,hr,hp,he,i,hc⟩

theorem planar_input (hb : 0 < β) (hle : β ≤ criticalBeta 2) : Input (XY.freeState β) :=
  Input.of_zero (by decide) hb (zero_two_of_le hb hle)
    (XY.freeState_stationary hb.le) (XY.freeState_gibbs β)

/-- The free state used for the two-point estimates is itself the
state to which the full field extraction applies. -/
theorem input_at_chi : Input (XY.freeState betaChi) :=
  Input.of_zero (by decide) state_at_chi.pos state_at_chi.zero
    state_at_chi.stationary state_at_chi.gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh
end
