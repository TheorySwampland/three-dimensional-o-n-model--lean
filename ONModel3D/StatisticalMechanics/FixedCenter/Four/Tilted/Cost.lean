module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Tilted.Law
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Rate
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle.Modulus

/-! A volume bound of second order for the logarithm of the normalizing constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Tilted

open Finset MeasureTheory PhaseDiagram Moderate LeeYang
open Four.Stream
open Large.Plane (localRatio)
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ B : ℝ}

variable [Fintype V] [Fintype E] (G : Graph N V E) (t : E → ℝ)

omit [Fintype V] in
theorem norm_bias_le {u : ℝ} (hu : u ≤ 1) (ht : ∀ e, |t e| ≤ u) (σ : V → Spin N) :
    ‖bias G t σ‖ ≤ Real.exp (Fintype.card E * G.β * u^2) := by
  rw [bias,Complex.norm_exp,Real.exp_le_exp,Large.twist]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
  rw [mul_assoc,← card_univ, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro e _
  have hg := Large.Angle.abs_contact_le G.axes.ab (σ (G.u e)) (σ (G.v e))
  have hw := Large.Charge.cosh_sub_one_le (abs_nonneg (t e)) ((ht e).trans hu)
  rw [Real.cosh_abs] at hw
  refine (mul_le_of_le_one_right (mul_nonneg G.pos.le
    (sub_nonneg.mpr (Real.one_le_cosh _))) ((le_abs_self _).trans hg)).trans ?_
  exact mul_le_mul_of_nonneg_left (hw.trans (pow_le_pow_left₀ (abs_nonneg _) (ht e) _)) G.pos.le

theorem gain_le {u : ℝ} (hu : u ≤ 1) (ht : ∀ e, |t e| ≤ u) :
    gain G t ≤ Fintype.card E * G.β * u^2 := by
  have := Record.law_probability G.continuous_H
  rw [← Real.exp_le_exp,exp_gain, ← abs_of_pos (mass_pos G t),← Real.norm_eq_abs,
    ← Complex.norm_real,← integral_bias]
  simpa using norm_integral_le_of_norm_le_const
    (μ := Record.law G.H) (ae_of_all _ fun σ => norm_bias_le G t hu ht σ)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Tilted
end
