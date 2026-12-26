module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Box.Geometry

/-! The common support box contains the whole translated inner sample. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample

theorem mem_patch (i b : ℕ) (o x : Site) :
    x ∈ patch i b o ↔ ‖x-o‖ ≤ (2:ℝ)^(i+b) := by
  rw [patch, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using Critical.mem_box_norm.mp hy
  · intro h
    exact ⟨x-o, Critical.mem_box_norm.mpr (by simpa using h), sub_add_cancel x o⟩

theorem subset {b : ℕ} (hb : 2 ≤ b) (i : ℕ) (o : Site) : core i o ⊆ patch i b o := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  rw [mem_patch, add_sub_cancel_right, pow_add, mul_comm]
  exact (Box.inside hy).trans (mul_le_mul_of_nonneg_right
    ((by norm_num : (3:ℝ) ≤ 2^2).trans (pow_le_pow_right₀ (by norm_num) hb)) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample
