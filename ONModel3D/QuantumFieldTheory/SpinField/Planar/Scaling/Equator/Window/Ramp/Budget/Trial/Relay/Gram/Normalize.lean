module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Gram.Determinant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Normalization of the two-template determinant in the four
conditional densities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Gram

open StatisticalMechanics PhaseDiagram XY

variable {I E : Type} [Fintype I] [Fintype E] {A : E → ℝ}

/-- Denominators are products of a normalization for each end. On the
two mixed templates their product is exactly the one on the diagonal. -/
theorem defect_scale {p q u v : ℝ} (hp : 0 < p) (hq : 0 < q) (hu : 0 < u) (hv : 0 < v)
    (he : p * q = u * v) {z : ℝ} (hz : 0 < z) (a b c d : ℝ) :
    a / u + b / u - 2 * (c / p) * (d / q / (z / v)) =
      ((a + b) * z - 2 * c * d) / (u * z) := by
  have hf : 2 * (c / p) * (d / q / (z / v)) = (2 * c * d) / (u * z) := by
    calc
      _ = 2 * c * d * v / (p * q * z) := by field_simp
      _ = _ := by rw [he]; field_simp
  rw [hf]
  field_simp

theorem product_scale {p q u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (he : p * q = u * v) {z r : ℝ} (hz : 0 < z) (hr : 0 < r) (a b c d : ℝ) :
    2 * (a / p * (b / q) - c / p * (d / q)) / (z / v * (r / z)) =
      2 * (a * b - c * d) / (u * r) := by
  rw [div_mul_div_comm, div_mul_div_comm c, ← sub_div, he]
  field_simp

theorem rescale {u z c b f d ρ w : ℝ} (hu : 0 < u) (hz : 0 < z) (hc : 0 < c)
    (h : (f * c - b) ^ 2 ≤ ρ * w * d) :
    (c / z * (2 * (f / u) - 2 * b / (u * c))) ^ 2 ≤
      4 * (ρ / u) * (w / z) * (d / (u * z)) := by
  calc
    _ = (4 / (u * z) ^ 2) * (f * c - b) ^ 2 := by field_simp; ring
    _ ≤ (4 / (u * z) ^ 2) * (ρ * w * d) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp

/-- The determinant inequality in the four marginal normalizations.
Here the mixed scales are `s` and `t`, the original scale is `u`, and
`v` belongs to the doubly aligned template. -/
theorem normalized (q : E → Charge I) (hA : ∀ e, 0 ≤ A e)
    (a b : E → Circle) (p : Charge I)
    {s t u v : ℝ} (hs : 0 < s) (ht : 0 < t) (hu : 0 < u) (hv : 0 < v)
    (he : s * t = u * v) (hc : 0 < cosine q A 1 p) :
    let Z := partition q A
    let R z := cosine q A z p
    let S z := sine q A z p
    let d := Z (a*b) / u + Z (a/b) / u - 2 * (Z a / s) * (Z b / t / (Z 1 / v))
    let τ := R 1 / Z 1
    0 ≤ d ∧
      (τ * (2 * (R (a*b) / u) - 2 * (R a / s * (R b / t) - S a / s * (S b / t)) /
        (Z 1 / v * τ))) ^ 2 ≤ 4 * (Z (a*b) / u) * (cosine q A 1 (p ^ 2) / Z 1) * d := by
  dsimp only
  have hz := XY.partition_pos q A 1
  rw [defect_scale hs ht hu hv he hz, product_scale hu hv he hz hc]
  obtain ⟨hd,hL⟩ := determinant q hA a b p
  exact ⟨div_nonneg hd (mul_pos hu hz).le, rescale hu hz hc hL⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Gram
end
