module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Weight

/-! The remote amplification is paid by the 2(k+2) negative legs.
The same positive scalar multiplies the signed and positive samples.
The two limiting vectors carry their individual normalizations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection

open Cloud (Stage)
open Collision.Ring (Stack)
open Collision.Evolution (Ensemble)

def main (ν : State) (z : UnitFn) (Δ : ℝ) (S : Stack) (k : ℕ) (R : ℝ)
    (v w : ℝ × ℝ) (a : Stage) : Reading :=
  scaleReading (coefficient k / unit Δ R k) (field ν z S k R v w a)

def actual (p : Bool) (D : Ensemble) (ν : State) (z : UnitFn) (Δ : ℝ) (k : ℕ)
    (R s T : ℝ) (a : Stage) : Reading :=
  scaleReading (scale s T / unit Δ R k) (combined p D ν z k R a)

def positive (v : ℝ × ℝ) := 0 ≤ v.1 ∧ 0 ≤ v.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection
end
