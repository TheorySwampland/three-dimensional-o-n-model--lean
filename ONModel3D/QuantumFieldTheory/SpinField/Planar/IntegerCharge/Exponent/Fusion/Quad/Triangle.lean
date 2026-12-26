module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Law
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split.Triangle
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split

/-! The exchange inequality has the same six field units in every
term. Its continuum limit gives the triangle inequality after division
by the three two-point functions at the common anchor. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad

open Critical Scaling Scaling.Collision Filter QFTInfra.Foundation

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}
  {x y u v w : Point 2}

private theorem grid_triangle (h : Data ν S z μ Δ α) (j : ℕ) (x y u v w : Point 2) :
    four ν z j x y u v * row ν z j x w ≤
      four ν z j x y w v * row ν z j x u + four ν z j x y u w * row ν z j x v := by
  simp only [four, row, mul_mul_mul_comm ((z (Sample.step j)).val ^ 4) _
    ((z (Sample.step j)).val ^ 2), ← mul_add]
  exact mul_le_mul_of_nonneg_left (Exponent.Split.triangle h.free _ _ _ _ _) (by positivity)

theorem triangle (h : Data ν S z μ Δ α) (hc : Cross x y u v) (hx : x ≠ w) (hy : y ≠ w) :
    F ν z x y u v * powerKernel Δ x w ≤
      F ν z x y w v * powerKernel Δ x u + F ν z x y u w * powerKernel Δ x v := by
  by_cases hxy : x = y
  · simp [F, hxy]
  by_cases huw : u = w
  · simp [F, huw]
  by_cases hwv : w = v
  · simp [F, hwv]
  have hl : Cross x y w v := ⟨hx, hc.2.1, hy, hc.2.2.2⟩
  have hr : Cross x y u w := ⟨hc.1, hx, hc.2.2.1, hy⟩
  by_cases huv : u = v
  · rw [show F ν z x y u v = 0 by simp [F, huv], zero_mul]
    exact add_nonneg (mul_nonneg (nonneg h hl) (powerKernel_pos Δ hc.1).le)
      (mul_nonneg (nonneg h hr) (powerKernel_pos Δ hc.2.1).le)
  exact le_of_tendsto_of_tendsto ((four_limit h hc hxy huv).mul (row_limit h hx))
    (((four_limit h hl hxy hwv).mul (row_limit h hc.1)).add
      ((four_limit h hr hxy huw).mul (row_limit h hc.2.1)))
    (Eventually.of_forall fun j => grid_triangle h j x y u v w)

theorem dist_triangle (h : Data ν S z μ Δ α) (hc : Cross x y u v) (hx : x ≠ w) (hy : y ≠ w) :
    D ν z Δ x y u v ≤ D ν z Δ x y u w + D ν z Δ x y w v := by
  have hu := powerKernel_pos Δ hc.1
  have hv := powerKernel_pos Δ hc.2.1
  have hw := powerKernel_pos Δ hx
  unfold D
  field_simp
  simpa only [add_comm, mul_comm] using triangle h hc hx hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad
