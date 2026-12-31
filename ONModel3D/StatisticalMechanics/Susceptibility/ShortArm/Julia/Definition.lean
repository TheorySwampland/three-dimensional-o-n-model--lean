module

public import ONModel3D.StatisticalMechanics.LeeYang.Tube
public import ONModel3D.StatisticalMechanics.LeeYang.Taylor
public import ONModel3D.StatisticalMechanics.LeeYang.Stable

/-! The negative logarithmic derivative of a stable approximant,
restricted to a curve with prescribed real endpoints and equal tangents. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Julia

open MvPolynomial LeeYang

variable {ι : Type*}

def bend (z : ℂ) := z / (1 - 2*z)

def curve (x u v : ι → ℝ) (z : ℂ) (i : ι) :=
  (x i : ℂ) + z * (u i : ℂ) + bend z * (v i : ℂ)

variable [Fintype ι]

def curvature (P : MvPolynomial ι ℝ) (x w e : ι → ℝ) :=
  eval x (dir w P) / eval x P * (eval x (dir e P) / eval x P) -
    eval x (dir e (dir w P)) / eval x P

def ratio (P : MvPolynomial ι ℝ) (x w u v : ι → ℝ) (z : ℂ) :=
  -(complexEval (curve x u v z) (dir w P) / complexEval (curve x u v z) P)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Julia
end
