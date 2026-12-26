module

public import ONModel3D.StatisticalMechanics.Susceptibility.Weak.Trial

/-! The finite bound to be passed to the lattice at each prescribed octave. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Weak

open PhaseDiagram.Threshold (Side)

def Shell (N : ℕ+) (β : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ {s : ℝ} {n a : ℕ} {L : Side} (P : Trial N β s n a L),
    Small P A → Response.shell a P.K ≤ C * s * (Annulus.width s / (a : ℝ)) ^ 4

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Weak
end
