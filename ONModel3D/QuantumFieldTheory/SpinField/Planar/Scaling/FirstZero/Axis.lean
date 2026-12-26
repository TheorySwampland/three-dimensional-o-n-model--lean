module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Axis.Integral

/-! Finite two-source products are entire and their zeros lie on the
imaginary axis. At order zero the product is identically one. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero

variable {μ : FieldLaw 2} {A : Source}

theorem finite_axis (hm : RegularLaw μ) (ha : Valid A) (k : ℕ) (t : ℂ)
    (ht : finite μ A k t = 0) : t.re = 0 := by
  by_cases hk : k = 0
  · subst k
    simp [finite] at ht
  rw [Axis.finite_line hm.products ha] at ht
  have he := Axis.line_axis hm.stable _ _ ht
  rw [Complex.div_natCast_re] at he
  exact (div_eq_zero_iff.mp he).resolve_right (Nat.cast_ne_zero.mpr hk)

theorem finite_entire (hm : RegularLaw μ) (ha : Valid A) (k : ℕ) :
    Differentiable ℂ (finite μ A k) := by
  rw [funext (Axis.finite_line hm.products ha k)]
  exact (Axis.line_entire (table μ) (Axis.slots ha k) [] []).comp (differentiable_id.div_const _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero
