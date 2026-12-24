module

public import ONModel3D.StatisticalMechanics.Stiffness.Generator.Result
public import ONModel3D.StatisticalMechanics.Stiffness.Merge.Input
public import ONModel3D.StatisticalMechanics.Stiffness.Spectrum.Zero
public import ONModel3D.StatisticalMechanics.Stiffness.Window.Gain

/-! At zero magnetization every twist response vanishes when the spin has at
least four components: the gain of a small slope is at most the stiffness of
the cube, and merging two orthogonal planes halves the stiffness. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness

open Filter MeasureTheory
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem response_zero_of_four (hN : 4 ≤ N.val) (hβ : 0 < β)
    (hz : spontaneousMagnetization N β = 0) (hν : IsPhase β ν)
    {T S : SpinSpace N →L[ℝ] SpinSpace N} (hT : T.adjoint = -T) (hS : S.adjoint = -S) :
    HasResponse β ν T S 0 := by
  have hpq : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hl := Merge.vanish_of_prism hN hβ.le hpq fun q hq δ hδ =>
    Window.exists_gain hpq hβ hz hq hδ
  exact hν.response_zero hβ hz hpq
    (Spectrum.hasResponse_zero_of_bulkRate hβ hz hν.stationary hν.gibbs hpq hl.1) hT hS

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness
end
