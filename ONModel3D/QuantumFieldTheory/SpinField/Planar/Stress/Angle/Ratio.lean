module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Separated

/-! A cubic bound for a moving ratio of diameter to separation.
All patches use the same twist constant, even if the smaller scale
and the aspect ratio both vary along a sequence. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle

private theorem patch_count {a : ℝ} (ha : 0 ≤ a) :
    (((2 * ⌈a * 10⌉₊ + 1 : ℕ)^3 : ℕ) : ℝ) ≤ (20 * a + 3)^3 := by
  push_cast
  apply pow_le_pow_left₀ (by positivity)
  linarith only [Nat.ceil_lt_add_one (show 0 ≤ a * 10 by positivity)]

/-- The source needs to be bounded on one side only. -/
theorem uniformCross_polynomial (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 ≤ a → ∀ s : ℝ, 5 ≤ s →
      ∀ (c : Site) (D S T : Finset Site),
        (∀ x ∈ S, ‖x - c‖ ≤ a * s) →
        (∀ x ∈ S, ∀ y ∈ T, s ≤ ‖y - x‖) → UniformCross D S T ((20 * a + 3)^3 * C) := by
  obtain ⟨C,hC,hinner⟩ := uniformCross_inner_all ht
  refine ⟨C,hC,?_⟩
  intro a ha s hs c D S T hS hsep
  let r := ⌊s / 5⌋₊
  have hr : 1 ≤ r := Nat.floor_pos.mpr (by linarith)
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hl : (r : ℝ) ≤ s / 5 := Nat.floor_le (by linarith)
  have hu : s / 5 < (r : ℝ) + 1 := Nat.lt_floor_add_one _
  refine UniformCross.mono (uniformCross_patches (d := ⌈a * 10⌉₊) hr hC.le (hinner r hr)
    c D S T ?_ ?_) (mul_le_mul_of_nonneg_right (patch_count ha) hC.le)
  · intro x hx
    rw [Critical.mem_box_norm, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    exact (hS x hx).trans (calc
      a * s ≤ a * (10 * (r + 1 : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) ha
      _ = a * 10 * (r + 1 : ℝ) := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
  · intro x hx y hy hmem
    have hle := Critical.mem_box_norm.mp hmem
    rw [Nat.cast_mul, Nat.cast_ofNat] at hle
    linarith only [hl, hs, hle, hsep x hx y hy]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle
end
