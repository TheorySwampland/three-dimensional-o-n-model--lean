module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Germ

/-! Matrix elements of a translated point field before and after
removing both heat factors. The equal-time restriction gives the
two terms needed in the local commutator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace

open Filter Set UniqueCFT.Geometry.Wedge
open scoped Topology InnerProductSpace


variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {R : ℝ × ℂ → Motion H} {p : ℝ → H →L[ℂ] H} {κ : Type*}

variable (g : Germ R p κ)

def matrix (z v : H) (k : κ) (ε : ℝ) (x : ℝ × ℂ) : ℂ :=
  ⟪z,R x (g.op k ε ε (R (-x) v))⟫_ℂ

def boundary (z v : H) (k : κ) (x : ℝ × ℂ) : ℂ :=
  limUnder (𝓝[>] (0:ℝ)) fun ε => matrix g z v k ε x

def trace (z v : H) (k : κ) (y : ℂ) : ℂ := boundary g z v k (0,y)

def jump [CompleteSpace H] (z : H) (A : H →L[ℂ] H) (v : H) (k : κ) (y : ℂ) : ℂ :=
  trace g z (A v) k y - trace g (ContinuousLinearMap.adjoint A z) v k y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace
end
