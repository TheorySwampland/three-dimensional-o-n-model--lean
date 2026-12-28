module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Power.Two

/-! # A strict gain over the square-root bound at either or both endpoints -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin


/-- The same exponent, constant and separation threshold apply to the
single-end and double-end estimates. -/
theorem SmallCross.power (h : SmallCross) :
    ∃ σ C K : ℝ, 1/2 < σ ∧ 0 < C ∧ 0 < K ∧ PowerOne σ C K ∧ PowerCross σ C K := by
  obtain ⟨b,hb,σ,hσ,hd⟩ := Power.decay h
  have hb' : (0:ℝ) < b := Nat.cast_pos.mpr (by omega)
  let C₁ := 4*(2*(b:ℝ))
  let C₂ := 4*(2*b*8^σ : ℝ)^2
  have hc₁ : 0 < C₁ := by unfold C₁; positivity
  have hc₂ : 0 < C₂ := by unfold C₂; positivity
  refine ⟨σ, C₁+C₂, 8*b, hσ, add_pos hc₁ hc₂, by positivity, ?_, ?_⟩
  · intro s R hs hR c Ω S T hS hT u hu
    have hr : (b:ℝ)*s ≤ R := by
      nlinarith only [hR, mul_nonneg hb'.le (Nat.cast_nonneg (α := ℝ) s)]
    exact (hd.one hb s R hs hr c Ω S T hS hT u hu).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hc₂.le) (by positivity))
  · intro s t hs ht c d hsep Ω S T hS hT u hu
    refine (hd.two hb hσ s t hs ht c d hsep Ω S T hS hT u hu).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc₁.le) (by positivity)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin
end
