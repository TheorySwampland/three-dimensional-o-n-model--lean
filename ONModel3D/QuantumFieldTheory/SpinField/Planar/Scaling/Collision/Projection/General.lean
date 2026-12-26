module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Gauge

/-! The remote unit belongs to the actual two-point function.
The full and signed readings share this same scalar. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection

open Cloud (Stage)
open Collision.Ring (Stack Gauge homogeneous)
open Collision.Evolution (Ensemble)

def unitAt (Γ : Gauge) (R : ℝ) (k : ℕ) := Γ.radial R ^ (2*(k+2))

def mainAt (ν : State) (z : UnitFn) (Γ : Gauge) (S : Stack) (k : ℕ) (R : ℝ)
    (v w : ℝ × ℝ) (a : Stage) : Reading :=
  scaleReading (coefficient k / unitAt Γ R k) (field ν z S k R v w a)

def actualAt (p : Bool) (D : Ensemble) (ν : State) (z : UnitFn) (Γ : Gauge) (k : ℕ)
    (R s T : ℝ) (a : Stage) : Reading :=
  scaleReading (scale s T / unitAt Γ R k) (combined p D ν z k R a)

theorem unit_pos_at (Γ : Gauge) {R : ℝ} (hr : 0 < R) (k : ℕ) : 0 < unitAt Γ R k :=
  pow_pos (Γ.positive hr) _

theorem unit_power (Δ : ℝ) : unitAt (homogeneous Δ) = unit Δ := rfl

theorem main_power (ν : State) (z : UnitFn) (Δ : ℝ) :
    mainAt ν z (homogeneous Δ) = main ν z Δ := rfl

theorem actual_power (p : Bool) (D : Ensemble) (ν : State) (z : UnitFn) (Δ : ℝ) :
    actualAt p D ν z (homogeneous Δ) = actual p D ν z Δ := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection
end
