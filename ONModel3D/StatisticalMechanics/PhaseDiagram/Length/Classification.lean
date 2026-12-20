module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.HarmonicLaw
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Compact

/-! The remaining variational input for exhausting the sphere,
continuity/sphere.md (1)–(4). All harmonics, including the second
harmonic at zero mean, are determined by the Gibbs specification. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Length

open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {i j : Fin N} {β : ℝ}

theorem HasMarks.radius_eq [CompactSpace (Family N β)] (h : HasMarks β i j)
    (hij : i ≠ j) (hN : 3 ≤ N.val) (hβ : 0 < β) (ν : Family N β) :
    radius ν = spontaneousMagnetization N β :=
  h.equal_length hij (by omega) hβ (secondReading hij.symm hN hβ)
    (highReadings hij.symm hN hβ) ν

theorem HasMarks.classification [CompactSpace (Family N β)] (h : HasMarks β i j)
    (hij : i ≠ j) (hN : 3 ≤ N.val) (hβ : 0 < β) :
    ClassifiesPhases β (maximalPhase (N := N) hβ) :=
  (maximalPhase_classifies_iff N hβ).mpr fun ν hν => h.radius_eq hij hN hβ ⟨ν,hν⟩

theorem classifies_of_reflections_and_marks (hij : i ≠ j) (hN : 3 ≤ N.val) (hβ : 0 < β)
    (hr : ∀ μ : ProbabilityMeasure (SpinConfiguration N), IsErgodicGibbsState β μ →
      IsReflectionPositiveState μ.toMeasure) (h : HasMarks β i j) :
    ClassifiesPhases β (maximalPhase (N := N) hβ) := by
  let _ := compact_of_reflections hr
  exact h.classification hij hN hβ

end Length

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
