module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Disc.Density

/-! Transfer the product volume bound to the centered Gaussian law.
The excess Gaussian cost is the exponential of one over twice β. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Disc

open MeasureTheory Real
open scoped ENNReal

variable {β C δ : ℝ}

theorem lintegral_bump (hβ : 0 < β) (hd : 0 < δ) (hd' : δ ≤ 1/2) (hs : δ*C^2 ≤ 1)
    (neg : Bool) {f : (Bool → ℂ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ q, f (bump C δ neg q) ∂Fill.row β) ≤
      ENNReal.ofReal (cost β) * ∫⁻ q, f q ∂Fill.row β := by
  let g (q : Bool → ℂ) := ENNReal.ofReal (density β q) * f q
  let k := ENNReal.ofReal (Real.exp (1/(2*β)))
  have hg : Measurable g := (measurable_density β).ennreal_ofReal.mul hf
  have hB := measurable_bump C δ neg
  have hi : (∫⁻ q, g (bump C δ neg q)) ≤ 4 * ∫⁻ q, g q := by
    rw [← lintegral_map hg hB]
    exact (lintegral_mono' (bump_volume C hd hd' neg) (le_refl g)).trans_eq
      (lintegral_smul_measure _ _)
  have hD := (measurable_density β).ennreal_ofReal
  rw [row_eq hβ, lintegral_withDensity_eq_lintegral_mul _ hD (by exact hf.comp hB),
    lintegral_withDensity_eq_lintegral_mul _ hD hf]
  calc
    _ ≤ ∫⁻ q, k * g (bump C δ neg q) := by
      refine lintegral_mono fun q => ?_
      have he := ENNReal.ofReal_le_ofReal (density_le hβ hd hd' hs neg q)
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le] at he
      exact (mul_le_mul_left he (f (bump C δ neg q))).trans_eq (mul_assoc _ _ _)
    _ = k * ∫⁻ q, g (bump C δ neg q) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ k * (4 * ∫⁻ q, g q) := mul_le_mul_right hi _
    _ = _ := by
      rw [cost, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat 4, mul_left_comm, mul_assoc]
      rfl

theorem map_bump (hβ : 0 < β) (hd : 0 < δ) (hd' : δ ≤ 1/2) (hs : δ*C^2 ≤ 1) (neg : Bool) :
    (Fill.row β).map (bump C δ neg) ≤ ENNReal.ofReal (cost β) • Fill.row β := by
  refine Measure.le_iff.mpr fun A hA => ?_
  rw [smul_apply,smul_eq_mul, ← lintegral_indicator_one hA, ← lintegral_indicator_one hA,
    lintegral_map (measurable_one.indicator hA) (measurable_bump _ _ _)]
  exact lintegral_bump hβ hd hd' hs neg (measurable_one.indicator hA)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Disc
end
