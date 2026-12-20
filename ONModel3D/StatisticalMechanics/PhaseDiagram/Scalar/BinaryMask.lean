module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.BinaryWeight
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.RevealCoin

/-! The open-edge table of two binary graphs and an independent
Bernoulli graph, continuity/scalar-variance/finite.md, lines 26–32. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Binary

open scoped Classical

def mask {l : ℕ} (D F ω : Bits l) : Bits l := fun i => D i || F i || ω i

theorem mask_apply {l : ℕ} (D F ω : Bits l) (i : ↥(bonds l)) :
    mask D F ω i = (D i || F i || ω i) := rfl

def H (β : ℝ) (l : ℕ) (p : Index l) (o : Bits l) : ℝ :=
  ∑ D : Bits l with allowed p D, ∑ F : Bits l with allowed 0 F, ∑ ω : Bits l,
    if mask D F ω = o then
      mass (Real.tanh β) D * mass (Real.tanh β) F * Reveal.weight ((Real.tanh β)^2) ω
    else 0

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Binary
end
