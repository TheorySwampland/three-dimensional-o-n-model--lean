module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Lifted.Ratio

/-! The unnormalized tilt of a prescribed terminal arrow configuration.
The ordinary angular denominator is retained. All zero-order Bessel
coefficients have been divided out in both factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood

open Finset MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side corner)
open Five.Angular (Flow)
open scoped Classical

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ b C K R d : ℝ}

def L (C K : ℝ) := 50000 * (1+C+K)^2

def mass [Fintype V] [Fintype E] (G : Graph N V E) (Δ : ℝ) (t : E → ℝ)
    (n : Flow (Side E)) (ω : World N V E m) :=
  let z := G.path Δ ω
  Chain.normal G.u G.v (G.k z true) (innerRate Δ z true) t n /
    Chain.partition G.u G.v (G.k z true) (innerRate Δ z true) 0

theorem L_nonneg (C K : ℝ) : 0 ≤ L C K := by unfold L; positivity

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood
end
