module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-! Forward finite differences as a linear operator on sequences. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone

def delta (h : ℕ) : Module.End ℝ (ℕ → ℝ) where
  toFun f i := f i - f (i+h)
  map_add' f g := by
    funext i
    simp only [Pi.add_apply]
    ring
  map_smul' c f := by
    funext i
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    ring

theorem delta_apply (h : ℕ) (f : ℕ → ℝ) (i : ℕ) :
    delta h f i = f i - f (i+h) := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone
end
