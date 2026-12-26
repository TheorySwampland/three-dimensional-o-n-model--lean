module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Reload.Base
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic

/-! The real and extended integrals can be read directly by summing
over the marked set before integrating the old and new worlds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Reload

open MeasureTheory Finset
open Four.Stream
open Five.Change (Moment)
open scoped ENNReal

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E]
  {G : Graph N V E} {m : ℕ} {Δ C R B : ℝ}
  {π : World N V E m → Finset E → ℝ} {ρ : World N V E m → ℝ}

theorem integral_base (G : Graph N V E) (hC : 1 ≤ C) (hκ : 1/2 ≤ Clip.κ m Δ R)
    (hp : Plan C π) {F : Sample N V E m → ℝ} (hf : Integrable F (base G m Δ C R π)) :
    (∫ z, F z ∂base G m Δ C R π) = ∑ I, ∫ x, π x I *
      (∫ y, F (x,I,y) ∂Fill.refill G m Δ C R I) ∂G.law m Δ := by
  rw [base] at hf ⊢
  rw [integral_sum_measure hf, tsum_fintype]
  refine sum_congr rfl fun I _ => ?_
  have := Fill.refill_probability G (zero_lt_one.trans_le hC)
    (lt_of_lt_of_le (by norm_num) hκ) I
  have hm : Measurable fun p : World N V E m × World N V E m => (p.1,I,p.2) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  have hw : Measurable fun p : World N V E m × World N V E m => ENNReal.ofReal (π p.1 I) :=
    ((hp.measurable I).comp measurable_fst).ennreal_ofReal
  have hi := (integrable_sum_measure_iff.mp hf).1 I
  have hi' := hi.comp_measurable hm
  unfold part at hi'
  have h := (integrable_withDensity_iff_integrable_smul' hw
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hi'
  simp only [Function.comp_apply, ENNReal.toReal_ofReal (hp.nonneg _ _), smul_eq_mul] at h
  rw [integral_map hm.aemeasurable hi.aestronglyMeasurable, part,
    integral_withDensity_eq_integral_toReal_smul hw (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp.nonneg _ _), smul_eq_mul]
  rw [integral_prod _ h]
  simp only [integral_const_mul]

theorem lintegral_joint (hC : 1 ≤ C) (hκ : 1/2 ≤ Clip.κ m Δ R)
    (hp : Plan C π) (ht : Tilt (G.law m Δ) ρ B) {F : Sample N V E m → ℝ≥0∞}
    (hf : Measurable F) :
    (∫⁻ z, F z ∂joint G m Δ C R π ρ) = ∑ I, ∫⁻ x, ENNReal.ofReal (ρ x * π x I) *
      (∫⁻ y, F (x,I,y) ∂Fill.refill G m Δ C R I) ∂G.law m Δ := by
  have hρ : Measurable fun z : Sample N V E m => ENNReal.ofReal (ρ z.1) :=
    (ht.measurable.comp measurable_fst).ennreal_ofReal
  rw [joint, lintegral_withDensity_eq_lintegral_mul _ hρ hf, lintegral_base G hC hκ hp (hρ.mul hf)]
  simp only [Pi.mul_apply, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ENNReal.ofReal_mul (ht.nonneg _), mul_assoc, mul_left_comm]

theorem integral_joint (hC : 1 ≤ C) (hκ : 1/2 ≤ Clip.κ m Δ R)
    (hp : Plan C π) (ht : Tilt (G.law m Δ) ρ B) {F : Sample N V E m → ℝ}
    (hf : Integrable F (joint G m Δ C R π ρ)) :
    (∫ z, F z ∂joint G m Δ C R π ρ) = ∑ I, ∫ x, (ρ x * π x I) *
      (∫ y, F (x,I,y) ∂Fill.refill G m Δ C R I) ∂G.law m Δ := by
  have hρ : Measurable fun z : Sample N V E m => ENNReal.ofReal (ρ z.1) :=
    (ht.measurable.comp measurable_fst).ennreal_ofReal
  have h := (integrable_withDensity_iff_integrable_smul' hρ
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hf
  rw [joint, integral_withDensity_eq_integral_toReal_smul hρ
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), integral_base G hC hκ hp h]
  simp only [ENNReal.toReal_ofReal (ht.nonneg _), smul_eq_mul, integral_const_mul, mul_assoc,
    mul_left_comm]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Reload
end
