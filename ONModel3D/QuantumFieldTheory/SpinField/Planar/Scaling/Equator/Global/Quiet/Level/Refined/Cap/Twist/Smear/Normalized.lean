module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Smear.Cut

/-! The truncated Gaussian preparation can be normalized by a single scalar independent of the interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Smear

open Filter MeasureTheory Set
open Complex (I)
open Real (exp)
open scoped Topology Real ComplexConjugate

variable {n : ℕ} {z w : ℂ} {s t L : ℝ}
open UniqueCFT.Modular
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : StandardSubspace H} {x y v : H}

theorem normalized (S : StandardSubspace H) (n : ℕ) (z : ℂ) (L : ℝ) (v : H) :
    ∃ φ : ℝ → ℂ, Continuous φ ∧ (∫ t in Icc (-L) L, ‖φ t‖) ≤ 1 ∧
      (budget n z)⁻¹ • cut S n z L v =
        ∫ t in Icc (-L) L, φ t • unitary S (-t) v := by
  have hb : 0 < budget n z := zero_lt_one.trans_le (budget_one n z)
  refine ⟨fun t => (budget n z)⁻¹ • conj (weight n z t),
    (show Continuous (fun _ : ℝ => (budget n z)⁻¹) from continuous_const).smul (Complex.continuous_conj.comp (continuous_weight n z)),?_,?_⟩
  · simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hb),Complex.norm_conj,
      integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (limit n (.inl (rfl : z = z)) (Icc (-L) L))
      (inv_pos.mpr hb).le).trans_eq (inv_mul_cancel₀ hb.ne')
  simp only [cut,smul_assoc,integral_smul]

theorem cut_norm (S : StandardSubspace H) (n : ℕ) (z : ℂ) (L : ℝ) (v : H) :
    ‖cut S n z L v‖ ≤ budget n z * ‖v‖ := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (limit n (.inl (rfl : z = z)) (Icc (-L) L)) (norm_nonneg v))
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le ((integrable_weight n z).norm.mul_const ‖v‖).integrableOn
    (.of_forall fun t => ?_)
  rw [norm_smul,Complex.norm_conj,LinearIsometryEquiv.norm_map]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Smear
end
