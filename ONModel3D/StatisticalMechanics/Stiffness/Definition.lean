module

public import ONModel3D.Definition.SpinSpectrum

/-!
# The stiffness of homogeneous phases and the XY free state
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness

open MeasureTheory
open scoped InnerProductSpace

/-- At one inverse temperature the same bulk stiffness `ρ` controls the twist
of every homogeneous pure phase. The ordered amplitude `A` is common to them. -/
structure ResponseLaw (N : ℕ+) (β ρ A : ℝ) : Prop where
  /-- The stiffness is nonnegative. -/
  nonneg : 0 ≤ ρ
  /-- Positive stiffness occurs exactly at nonzero spontaneous magnetization. -/
  onset : 0 < ρ ↔ 0 < spontaneousMagnetization N β
  /-- The ordered spin spectrum and the stiffness have a fixed product. -/
  product : 0 < spontaneousMagnetization N β →
    0 < A ∧ ρ * A = spontaneousMagnetization N β ^ 2
  /-- Each direction is realized, so the response formula tests actual states. -/
  realized : ∀ e : Spin N, ∃ ν, IsErgodicGibbsState β ν ∧
    magnetization ν = spontaneousMagnetization N β • e.val
  /-- Both spectra are evaluated in the given state. At zero magnetization
  the response vanishes and the direction does not enter the conclusion. -/
  phase : ∀ ν : ProbabilityMeasure (SpinConfiguration N), IsErgodicGibbsState β ν →
    ∃ e : Spin N, magnetization ν = spontaneousMagnetization N β • e.val ∧
      (∀ T S : SpinSpace N →L[ℝ] SpinSpace N, T.adjoint = -T → S.adjoint = -S →
        HasResponse β ν T S (ρ * ⟪T e.val, S e.val⟫_ℝ)) ∧
      (0 < spontaneousMagnetization N β → HasSpinAmplitude ν e A)
  /-- In XY, the infinite-volume free state measures the same stiffness,
  and the ordered set is the open ray above the onset of magnetization. -/
  xy : N.val = 2 → (0 < ρ ↔ criticalBeta N < β) ∧
    ∃ ν : ProbabilityMeasure (SpinConfiguration N), IsFreeBoundaryState β ν ∧
      ∀ e f : Spin N, ⟪e.val, f.val⟫_ℝ = 0 →
        HasResponse β ν (planeRotation e f) (planeRotation e f) ρ

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness
end
