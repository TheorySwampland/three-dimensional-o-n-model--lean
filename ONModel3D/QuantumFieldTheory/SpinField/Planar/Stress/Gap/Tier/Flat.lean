module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Definition
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # The two endpoints of the normal secant slope

The reflection inequality at heights zero and twice the current
height makes the secant slopes increase along a dyadic progression.
The derivative at zero and the bound at infinity force equality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

private theorem normal_double {P : ℝ → ℝ}
    (h₂ : ∀ t : ℝ, 0 < t → 2 * P t ≤ P 0 + P (2*t))
    (x : ℝ) (hx : 0 < x) : slope P 0 x ≤ slope P 0 (2*x) := by
    simp only [slope_def_field, sub_zero]
    rw [div_le_div_iff₀ hx (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (h₂ x hx) hx.le]

theorem normal_upper {P : ℝ → ℝ}
    (h₂ : ∀ t : ℝ, 0 < t → 2 * P t ≤ P 0 + P (2*t))
    (hb : ∃ B : ℝ, ∀ t : ℝ, 1 ≤ t → P t ≤ B)
    {t : ℝ} (ht : 0 < t) : P t ≤ P 0 := by
  have hs := normal_double h₂
  have hd : Tendsto (fun n : ℕ => (2 : ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have high : slope P 0 t ≤ 0 := by
    obtain ⟨B,hB⟩ := hb
    have he : Tendsto (fun n : ℕ => (2 : ℝ)^n * t) atTop atTop :=
      hd.atTop_mul_const ht
    refine ge_of_tendsto (f := fun n : ℕ => (B-P 0) / (2^n*t))
      (tendsto_const_nhds.div_atTop he) ?_
    filter_upwards [he.eventually (eventually_ge_atTop 1)] with n hn
    have hh : slope P 0 t ≤ slope P 0 (2^n*t) := by
      clear hn
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', mul_assoc]
        exact ih.trans (hs _ (by positivity))
    refine hh.trans ?_
    rw [slope_def_field, sub_zero]
    exact div_le_div_of_nonneg_right (by linarith [hB _ hn]) (by positivity)
  rw [slope_def_field, sub_zero, div_le_iff₀ ht, zero_mul] at high
  exact sub_nonpos.mp high

theorem normal_constant {P : ℝ → ℝ} (h₀ : HasDerivAt P 0 0)
    (h₂ : ∀ t : ℝ, 0 < t → 2 * P t ≤ P 0 + P (2*t))
    (hb : ∃ B : ℝ, ∀ t : ℝ, 1 ≤ t → P t ≤ B)
    {t : ℝ} (ht : 0 < t) : P t = P 0 := by
  have hs := normal_double h₂
  have hd : Tendsto (fun n : ℕ => (2 : ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have low : 0 ≤ slope P 0 t := by
    have he : Tendsto (fun n : ℕ => t / (2 : ℝ)^n) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop hd,
        .of_forall fun n => ne_of_gt (by positivity : 0 < t / (2 : ℝ)^n)⟩
    apply le_of_tendsto (h₀.tendsto_slope.comp he)
    refine .of_forall fun n => ?_
    change slope P 0 (t / 2^n) ≤ slope P 0 t
    induction n with
    | zero => simp
    | succ n ih =>
      have hh := hs (t / 2^(n+1)) (by positivity)
      rw [show 2 * (t / 2^(n+1)) = t / 2^n by rw [pow_succ]; field_simp] at hh
      exact hh.trans ih
  rw [slope_def_field, sub_zero, le_div_iff₀ ht, zero_mul] at low
  exact le_antisymm (normal_upper h₂ hb ht) (sub_nonneg.mp low)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
