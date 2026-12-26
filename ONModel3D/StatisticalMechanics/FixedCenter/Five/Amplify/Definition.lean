module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate.Weight
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Split.Weight

/-! Raising a set of exceptional squared radii before applying an imaginary
shift, with the original unshifted denominator, centerstep/transfer.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]

def raised (B : Finset V) (d w : V → ℝ) : V → ℝ := B.piecewise d w

def A (u v : E → V) (J t : E → ℝ) (d : V → ℝ) (B : Finset V) (w : V → ℝ) : ℝ :=
  Angular.F u v J t (raised B d w) - Angular.F u v J 0 w

def G (u v : E → V) (J t : E → ℝ) (b : ℝ) (d : V → ℝ) (B : Finset V)
    (w : V → ℝ) (i : V) : ℝ :=
  if i ∈ B then 0 else Coordinate.phi b (d i) (w i) *
    (Angular.slope u v J t (raised B d w) i - Angular.slope u v J 0 w i)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify
end
