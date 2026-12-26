module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Transform
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Span
import Mathlib.Tactic

/-! The centered spectral intensity per site and its relation to the scaled low-frequency readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open MeasureTheory Filter
open scoped Topology ComplexConjugate

variable {N L : ℕ+} {β ρ m δ t : ℝ} {r : ℕ} {k : Frequency}
variable [NeZero r]

def centered (N L : ℕ+) (β ρ m : ℝ) (r : ℕ) [NeZero r] (t : ℝ) (i : Fin N)
    (σ : Box L r → Spin N) (x : Box L r) :=
  (σ x).val i - if i = 0 then magnetic N L β ρ m r t else 0

def spectrum (N L : ℕ+) (β ρ m : ℝ) (r : ℕ) [NeZero r] (t : ℝ) (i : Fin N)
    (k : Frequency) :=
  (∫ σ, Complex.normSq (fourier L r k (centered N L β ρ m r t i σ))
    ∂ensemble N L β ρ m r t) / volume L r

theorem spectrum_nonneg (N L : ℕ+) (β ρ m : ℝ) (r : ℕ) [NeZero r] (t : ℝ) (i : Fin N)
    (k : Frequency) : 0 ≤ spectrum N L β ρ m r t i k :=
  div_nonneg (integral_nonneg fun _ => Complex.normSq_nonneg _)
    (volume_pos L (NeZero.pos r)).le

theorem reading_centered (hk : fundamental L r k) (hne : k ≠ 0)
    (β ρ m t : ℝ) (i : Fin N) (σ : Box L r → Spin N) :
    reading L r k i σ = fourier L r k (centered N L β ρ m r t i σ) /
      ((L.val : ℝ) * Real.sqrt (volume L r) : ℝ) := by
  unfold reading centered
  rw [fourier_sub_const hk hne]

theorem reading_square (hk : fundamental L r k) (hne : k ≠ 0) (β ρ m t : ℝ) (i : Fin N) :
    (∫ σ, Complex.normSq (reading L r k i σ) ∂ensemble N L β ρ m r t) =
      spectrum N L β ρ m r t i k / (L.val:ℝ)^2 := by
  simp only [reading_centered hk hne β ρ m t, map_div₀, Complex.normSq_ofReal,
    ← sq, mul_pow, Real.sq_sqrt (volume_pos L (NeZero.pos r)).le, integral_div]
  rw [spectrum, ← div_mul_eq_div_div, mul_comm (volume L r)]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
