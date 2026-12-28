module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Evidence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Signal
import Mathlib.Analysis.Normed.Algebra.Exponential

/-! A uniform factorial bound on even moments gives a common
subgaussian estimate on a possibly noncompact probability space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open MeasureTheory Filter
open scoped Topology InnerProductSpace
open Fixed.Construction
open scoped ENNReal

variable {Ω : Type} [MeasurableSpace Ω] {ν : ProbabilityMeasure Ω} {B : ℝ} {X : Ω → ℝ}

theorem controlled_of_even (hB : 0 ≤ B) (hx : Measurable X)
    (hi : ∀ k : ℕ, Integrable (fun ω => X ω ^ (2*k)) ν.toMeasure)
    (hm : ∀ k : ℕ, (∫ ω, X ω ^ (2*k) ∂ν.toMeasure) ≤ k.factorial * B^k) :
    Posterior.Controlled ν (Signal.rate B) (max 2 B) X := by
  let t := Signal.rate B
  have ht : 0 ≤ t := (Signal.rate_pos B).le
  have hs : t*B ≤ 1/2 := Signal.rate_mul_le le_rfl
  have hs' : t*B < 1 := hs.trans_lt (by norm_num)
  have hgeom := hasSum_geometric_of_lt_one (mul_nonneg ht hB) hs'
  have hterm (k : ℕ) :
      (∫⁻ ω, ENNReal.ofReal ((t * X ω^2)^k / k.factorial) ∂ν.toMeasure)
        ≤ ENNReal.ofReal ((t*B)^k) := by
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · refine ENNReal.ofReal_le_ofReal ?_
      simp only [mul_pow, ← pow_mul, integral_div, integral_const_mul]
      rw [div_le_iff₀ (by positivity : (0:ℝ) < k.factorial)]
      exact (mul_le_mul_of_nonneg_left (hm k) (pow_nonneg ht k)).trans_eq (by ring)
    · simp only [mul_pow, ← pow_mul]
      exact ((hi k).const_mul _).div_const _
    · exact Eventually.of_forall fun _ => by positivity
  let Y := fun ω => Real.exp (t * X ω^2)
  have hy : Measurable Y := (measurable_const.mul (hx.pow_const 2)).exp
  have hy' : ∀ ω, 0 ≤ Y ω := fun _ => (Real.exp_pos _).le
  have hle : (∫⁻ ω, ENNReal.ofReal (Y ω) ∂ν.toMeasure) ≤ ENNReal.ofReal 2 := by
    calc
      _ = ∫⁻ ω, ∑' k : ℕ, ENNReal.ofReal ((t * X ω^2)^k / k.factorial) ∂ν.toMeasure := by
        refine lintegral_congr_ae (Eventually.of_forall fun ω => ?_)
        dsimp only [Y]
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
        exact ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
          (NormedSpace.expSeries_div_summable _)
      _ = ∑' k : ℕ, ∫⁻ ω, ENNReal.ofReal ((t * X ω^2)^k / k.factorial) ∂ν.toMeasure :=
        lintegral_tsum fun _ => by fun_prop
      _ ≤ ∑' k : ℕ, ENNReal.ofReal ((t*B)^k) := tsum_le_tsum hterm
      _ ≤ ENNReal.ofReal 2 := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hgeom.summable,
          hgeom.tsum_eq]
        apply ENNReal.ofReal_le_ofReal
        rw [inv_le_iff_one_le_mul₀ (by linarith only [hs'] : 0 < 1 - t*B)]
        linarith only [hs]
  have hi' : Integrable Y ν.toMeasure :=
    (lintegral_ofReal_ne_top_iff_integrable hy.aestronglyMeasurable
      (Eventually.of_forall hy')).mp (hle.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hx, by simpa using hi 1, ?_, hi', ?_⟩
  · exact le_trans (by simpa using hm 1 : (∫ ω, X ω^2 ∂ν.toMeasure) ≤ B) (le_max_right ..)
  · rw [← ofReal_integral_eq_lintegral_ofReal hi' (Eventually.of_forall hy')] at hle
    exact ((ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 2)).mp hle).trans (le_max_left ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
