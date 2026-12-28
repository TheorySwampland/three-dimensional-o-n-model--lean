module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Slide.Half
import Mathlib.Tactic.Linarith

/-! Read the same-sign work directly from the two endpoint variations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Slide

variable {F F' : ℝ → ℝ → ℝ} {g : ℝ → ℝ → ℝ} {b B t x x' y d d' w : ℝ} {a : ℕ}

/-- The two equal-angle shapes have a common right endpoint and the
same total turn 2b. Their sliding identities and the isolated secant
at turn b determine the full integrated work. -/
theorem offset_of_variation {J J' E E' Y Z : ℝ}
    (hb : 0 < b)
    (h₁ : J = Z - 2 * b * d * half F (2 * b))
    (h₂ : J' = Z - 2 * b * d' * half F' (2 * b))
    (h₃ : b * d * mean F b = Y - E)
    (h₄ : b * d' * mean F' b = Y - E')
    (hw : b * w = (J' - E') - (J - E)) :
    w = offset F b d - offset F' b d' := by
  apply mul_left_cancel₀ hb.ne'
  unfold offset
  linarith only [h₁, h₂, h₃, h₄, hw]

/-- Integrated work costs at most one copy of the first radial jump
and two copies of the next two. No ceiling at the smaller angles is
required, even when x ≤ y ≤ x'. -/
theorem work_of_variation {J J' E E' Y Z : ℝ}
    (h : Secant F g B t x y d) (h' : Secant F' g B t x' y d')
    (hx : x ∈ band a) (hx' : x' ∈ band a) (hy : y ∈ band a)
    (hb : 0 < b) (hB : 8 * b ≤ B)
    (h₁ : J = Z - 2 * b * d * half F (2 * b))
    (h₂ : J' = Z - 2 * b * d' * half F' (2 * b))
    (h₃ : b * d * mean F b = Y - E)
    (h₄ : b * d' * mean F' b = Y - E')
    (hw : b * w = (J' - E') - (J - E)) :
    |w| ≤ jump g a b t + 2 * jump g a (2 * b) t + 2 * jump g a (4 * b) t :=
  work_le h h' hx hx' hy hb hB (offset_of_variation hb h₁ h₂ h₃ h₄ hw)

end Slide

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
