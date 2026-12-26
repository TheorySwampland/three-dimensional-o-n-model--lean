module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Thin.Predict

/-! Cut the two sides separately. The left test only needs its dual moment and the right prediction uses the doubled moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Thin

open Finset MeasureTheory Cumulant

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F Z : Ω → ℝ} {B δ : ℝ} {q : ℕ}

theorem pair_le (hz : Dual μ q Z) (hf : Tame F)
    (hB : 0 ≤ B) (hm : ∫ ω, |F ω|^q ∂μ ≤ B^q) :
    |∫ ω, Z ω * F ω ∂μ| ≤ B := by
  have hq := hz.order
  have hq' : 1 < (q:ℝ) := by exact_mod_cast hq
  have hc := Real.HolderConjugate.conjExponent hq'
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hc.symm
    (.of_forall fun ω => abs_nonneg (Z ω)) (.of_forall fun ω => abs_nonneg (F ω))
    (tame_lp hz.tame.abs μ _) (tame_lp hf.abs μ _)
  have ht : 0 ≤ ∫ ω, |Z ω| ^ (q:ℝ).conjExponent ∂μ :=
    integral_nonneg fun _ => by positivity
  refine abs_integral_le_integral_abs.trans ?_
  simp only [abs_mul]
  refine hh.trans ((mul_le_of_le_one_left (Real.rpow_nonneg
    (integral_nonneg fun _ => by positivity) _) (Real.rpow_le_one ht hz.norm
      (one_div_nonneg.mpr hc.symm.nonneg))).trans ?_)
  simp only [Real.rpow_natCast,one_div]
  exact (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hm
    (inv_nonneg.mpr hc.nonneg)).trans_eq (Real.pow_rpow_inv_natCast hB (by omega))

theorem tail_le (hf : Tame F) (hd : 0 < δ) (hb : 0 < B)
    (hm : ∫ ω, |F ω|^(2*q) ∂μ ≤ B^(2*q)) :
    ∫ ω, |F ω - clip (B/δ) F ω|^q ∂μ ≤ (δ*B)^q := by
  have he (ω : Ω) : |F ω - clip (B/δ) F ω| ≤ (δ/B)*|F ω|^2 := by
    by_cases h : |F ω| ≤ B/δ
    · obtain ⟨h₁,h₂⟩ := abs_le.mp h
      rw [clip,min_eq_left h₂,max_eq_right h₁,sub_self,abs_zero]
      positivity
    refine (clip_diff (F ω) _ (by positivity)).trans ?_
    rw [sq,← mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (by
      rw [div_mul_eq_mul_div,one_le_div hb,mul_comm]
      exact (div_le_iff₀ hd).mp (le_of_not_ge h))
  have hh (ω : Ω) : |F ω - clip (B/δ) F ω|^q ≤ (δ/B)^q*|F ω|^(2*q) := by
    simpa only [mul_pow,pow_mul] using pow_le_pow_left₀ (abs_nonneg _) (he ω) q
  refine (integral_mono ((hf.sub (hf.clip _)).abs.pow q).integrable
    (((hf.abs.pow _).integrable).const_mul _) hh).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq ?_
  rw [pow_mul,← mul_pow]
  congr 1
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Thin
end
