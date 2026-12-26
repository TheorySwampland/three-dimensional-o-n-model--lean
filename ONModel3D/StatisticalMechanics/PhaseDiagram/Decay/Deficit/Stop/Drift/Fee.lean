module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Mark
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Tree.Moment

/-! The two choices of the strength of each mark. The bound with no strong mark is
pointwise. The bound with one or two strong marks is in the corresponding external moment.
See positive/insert.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open Schatten

variable {Ω : Type} [Fintype Ω] {R : ℕ}

/-- A path cost with a single mark. -/
structure One (T : Schatten.Tree Ω) (p δ B C : ℝ) (I : Mark R) (X : Ω → ℝ) : Prop where
  nonneg : ∀ ω, 0 ≤ X ω
  weak : ∀ ω, X ω ≤ C * I.size^(δ/2)
  strong : T.moment p X ≤ C * B * I.size^δ

/-- A path cost with one mark on each side. -/
structure Two (T : Schatten.Tree Ω) (p δ B C : ℝ) (I I' : Mark R) (X : Ω → ℝ) : Prop where
  nonneg : ∀ ω, 0 ≤ X ω
  weak : ∀ ω, X ω ≤ C * I.size^(δ/2) * I'.size^(δ/2)
  left : T.moment p X ≤ C * B * I.size^δ * I'.size^(δ/2)
  right : T.moment p X ≤ C * B * I.size^(δ/2) * I'.size^δ
  both : T.moment (p/2) X ≤ C * B^2 * I.size^δ * I'.size^δ

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
