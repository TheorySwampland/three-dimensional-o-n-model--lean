module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Colour.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Moment.Angle

/-! One-site angular integration for the two edge colours. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Moment

open MeasureTheory

/-- The common radius contributes one factor of its square for every
pair of incident edge ends, including the two ends of a loop. -/
theorem integral {q : ℝ} (hq : 0 ≤ q) (a b : ℕ) :
    (∫ η : Spin 2, (Real.sqrt q * η.val 0)^a * (Real.sqrt q * η.val 1)^b ∂sphereLaw 2) =
      Colour.M q a b := by
  have h (η : Spin 2) : (Real.sqrt q * η.val 0)^a * (Real.sqrt q * η.val 1)^b =
      Real.sqrt q ^ (a + b) * (η.val 0 ^ a * η.val 1 ^ b) := by
    rw [mul_pow, mul_pow, pow_add]
    ring
  simp only [h, integral_const_mul, Colour.M]
  split
  next he =>
    obtain ⟨i, rfl⟩ := even_iff_two_dvd.mp he.1
    obtain ⟨j, rfl⟩ := even_iff_two_dvd.mp he.2
    rw [even, ← Nat.mul_add, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
      pow_mul, Real.sq_sqrt hq]
    ring
  next he => rw [zero he, mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Moment
