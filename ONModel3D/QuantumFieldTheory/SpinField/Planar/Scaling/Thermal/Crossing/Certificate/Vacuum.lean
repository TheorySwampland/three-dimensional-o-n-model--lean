module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate.Dimension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate.Group

/-! The coefficient check for the vacuum gives strict positivity even at
the magnetic dimension endpoints, where only one monomial survives. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate

open Finset

private theorem slice_zero (C : Table) (h n : ℕ) :
    slice C h n 0 0 = (dimCoeff C h 0 0 n : ℝ) := by
  rw [slice, sum_eq_single_of_mem 0 (by simp)]
  · rw [sum_eq_single_of_mem 0 (by simp)]
    · simp
    · intro b _ hb
      simp [zero_pow hb]
  · intro a _ ha
    simp [zero_pow ha]

theorem vacuum_pos {C : Table} {h : ℕ} {Δ : ℝ} (hc : checkVacuum C h = true)
    (hh : 10 < h) (h₁ : 1 / 2 ≤ Δ) (h₂ : Δ ≤ h / 20) : 0 < polynomial C Δ 0 0 := by
  obtain ⟨x,y,hxy⟩ := dimension_coordinates hh h₁ h₂
  apply pos_of_mul_pos_right _ (show 0 ≤ (20:ℝ)^11 by norm_num)
  rw [← slice_value C 0 0 hxy]
  refine hxy.sum_pos fun n hn => ?_
  rw [slice_zero]
  simpa [value] using value_pos (each_iff.mp hc n hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate
