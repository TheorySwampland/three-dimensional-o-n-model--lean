module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Weight
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Wall

/-! The magnetic point moves, while the scalar insertion stays at the
origin. The two corrections use the same normalized scalar reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing

open Direction Synchronous QuantumFieldTheory.SpinField
open NonGaussian.Threshold (axial)

def unit (ν : Law) (s : ℕ) : ℝ := Real.sqrt (axial ν s)

def leg (ν : Law) (s : ℕ) (v : Site) (k : Fin 2) : Reading :=
  ⟨fun σ => (σ v).val k / unit ν s, by fun_prop⟩

theorem leg_apply (ν : Law) (s : ℕ) (v : Site) (k : Fin 2) (σ : SpinConfiguration 2) :
    leg ν s v k σ = (σ v).val k / unit ν s := rfl

/-- The argument `X` already includes the inverse exterior prediction norm.
For `o = true` both magnetic points enter the centered difference. -/
def arm (ν : Law) (X : Reading) (d : Fin 3) (s : ℕ) (o : Bool) (c : ℝ) (k : Fin 2) :
    Reading :=
  (X - c • (1 : Reading)) *
    (if o then (1/2 : ℝ) • (leg ν s (Pi.single d (s:ℤ)) k - leg ν s (-(Pi.single d (s:ℤ))) k)
     else leg ν s (Pi.single d (s:ℤ)) k)

theorem arm_apply (ν : Law) (X : Reading) (d : Fin 3) (s : ℕ) (o : Bool) (c : ℝ)
    (k : Fin 2) (σ : SpinConfiguration 2) :
    arm ν X d s o c k σ = (X σ - c) * (if o then (1/2 : ℝ) *
      ((σ (Pi.single d (s:ℤ))).val k / unit ν s - (σ (-(Pi.single d (s:ℤ)))).val k / unit ν s)
      else (σ (Pi.single d (s:ℤ))).val k / unit ν s) := by
  cases o <;> simp [arm, leg_apply]
  rw [mul_left_comm]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing
end
