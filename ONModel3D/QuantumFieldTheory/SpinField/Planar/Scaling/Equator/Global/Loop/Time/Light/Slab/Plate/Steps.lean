module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Parameters
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Ordinary
import Mathlib.Tactic.Positivity

/-! # Simultaneous room for both oblique strides -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate

open Matrix
open Chess (openPath)
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator


/-- Space required by one pair of oblique samples and the ordinary sample. -/
theorem stride_room {m S p R : ℕ}
    (hs : 1000 ≤ S) (hp : 16*S ≤ p) (hr : 20*p*m ≤ R) :
    4*(S*m) ≤ R ∧
    ∀ k l : ℕ, k ≤ 2*m → l ≤ 2*m →
      200*(m : ℤ) + |(p : ℤ)*k| + |4*(p : ℤ)*l| ≤ R := by
  have h₁ := Nat.mul_le_mul_right m hp
  have h₂ := Nat.mul_le_mul_right m hs
  rw [Nat.mul_assoc] at hr h₁
  refine ⟨by omega, fun k l hk hl => ?_⟩
  have hv := Nat.mul_le_mul_left p hk
  have hw := Nat.mul_le_mul_left p hl
  rw [Nat.mul_left_comm] at hv hw
  rw [abs_of_nonneg (by positivity : 0 ≤ (p:ℤ)*k),
    abs_of_nonneg (by positivity : 0 ≤ 4*(p:ℤ)*l), mul_assoc]
  exact_mod_cast (show 200*m+p*k+4*(p*l) ≤ R by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate
end
