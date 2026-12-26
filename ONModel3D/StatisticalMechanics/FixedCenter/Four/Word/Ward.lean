module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Torque

/-! The signed integration-by-parts formula and its normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word


open MeasureTheory PhaseDiagram

variable {V E : Type} [Fintype V] [Fintype E] (χ : E → XY.Charge V) {A B : E → ℝ}
variable {D : V → ℝ} {a : E → ℝ} {p : XY.Charge V} {n : ℝ}

theorem ward_coefficient (A : E → ℝ) (hχ : ∀ e, Degree D (χ e) (a e))
    (hp : Degree D p n) :
    n * XY.coefficient χ A p = ∑ e, A e * a e / 2 *
      (XY.coefficient χ A (p / χ e) - XY.coefficient χ A (p * χ e)) := by
  have hw := XY.continuous_angleWeight χ A 1
  have hi (e : E) : Continuous fun θ => A e * a e * XY.im (χ e θ) *
      (XY.im (p θ) * XY.angleWeight χ A 1 θ) :=
    (continuous_const.mul (XY.continuous_im.comp (map_continuous (χ e)))).mul
      ((XY.continuous_im.comp (map_continuous p)).mul hw)
  rw [torque_integral χ A hχ hp]
  simp only [torque, Finset.sum_mul]
  rw [integral_finsetSum _ fun e _ => (hi e).integrable_of_hasCompactSupport
    (.of_compactSpace _)]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [mul_assoc (A e * a e), integral_const_mul, sine_product]
  ring

theorem ward (A : E → ℝ) (hχ : ∀ e, Degree D (χ e) (a e)) (hp : Degree D p n) :
    n * XY.fourier χ A p = ∑ e, A e * a e / 2 *
      (XY.fourier χ A (p / χ e) - XY.fourier χ A (p * χ e)) := by
  rw [XY.fourier, ← mul_div_assoc, ward_coefficient χ A hχ hp, Finset.sum_div]
  exact Finset.sum_congr rfl fun e _ => by unfold XY.fourier; ring

theorem ibp (hA : ∀ e, 0 ≤ A e) (hχ : ∀ e, Degree D (χ e) (a e))
    (hp : Degree D p n) (hn : 1 ≤ |n|) :
    XY.fourier χ A p ≤ ∑ e, A e * |a e| / 2 *
      (XY.fourier χ A (p / χ e) + XY.fourier χ A (p * χ e)) := by
  have hc := XY.fourier_nonneg χ hA p
  refine (le_mul_of_one_le_left hc hn).trans ?_
  rw [← abs_of_nonneg hc, ← abs_mul, ward χ A hχ hp]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [abs_mul, abs_div, abs_mul, abs_of_nonneg (hA e), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg
    (mul_nonneg (hA e) (abs_nonneg _)) zero_le_two)
  have h₁ := XY.fourier_nonneg χ hA (p / χ e)
  have h₂ := XY.fourier_nonneg χ hA (p * χ e)
  exact abs_le.mpr ⟨by linarith only [h₁], by linarith only [h₂]⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
