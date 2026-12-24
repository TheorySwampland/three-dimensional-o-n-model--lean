module

public import ONModel3D.StatisticalMechanics.Stiffness.Generator.Result
public import ONModel3D.StatisticalMechanics.Stiffness.Spectrum.Zero
public import ONModel3D.StatisticalMechanics.Stiffness.Deficit.Scale

/-! At zero magnetization every twist response vanishes for three components.
The third component adds to the pressure increase of a small rotation a share
of the stiffness which is not summable over the scales, while the magnetization
in a small field has a power bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness

open MeasureTheory

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem response_zero_of_three (hN : N.val = 3) (hβ : 0 < β)
    (hz : spontaneousMagnetization N β = 0) (hν : IsPhase β ν)
    {T S : SpinSpace N →L[ℝ] SpinSpace N} (hT : T.adjoint = -T) (hS : S.adjoint = -S) :
    HasResponse β ν T S 0 := by
  have h01 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have h02 : (⟨0, by omega⟩ : Fin N) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
  have h12 : (⟨1, by omega⟩ : Fin N) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
  exact hν.response_zero hβ hz h01
    (Spectrum.hasResponse_zero_of_bulkRate hβ hz hν.stationary hν.gibbs h01
      (Deficit.tendsto_bulkRate_zero hN.ge (by omega) h01 h02 h12 hβ hz)) hT hS

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness
end
