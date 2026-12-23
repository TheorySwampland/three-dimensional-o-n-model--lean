module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk.Spread
public import Mathlib.Algebra.Order.Ring.Pow

/-! Starting at depth `l` below a plane, the walk remains below it with mass at most a constant times `√(M/n)`, where `M` bounds the potential of the ball of radius `l`. The constant is universal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk

open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace

variable {U k : Space → ℝ≥0∞} {c : ℝ≥0∞} {S : Set Space} {x e : Space} {l M p : ℝ} {m n : ℕ}

theorem power_decay (hp : 0 ≤ p) (hp' : p ≤ 1) (hM : 1 ≤ M) (hm : (m:ℝ) ≤ 144*M+1)
    (h : p^m < 3/4) (n : ℕ) : p^n ≤ 25 * √(M/((n:ℝ)+1)) := by
  have hn : (0:ℝ) < (n:ℝ)+1 := by positivity
  have h₁ := one_add_mul_le_pow (show -2 ≤ p-1 by linarith only [hp]) m
  rw [add_sub_cancel] at h₁
  have h₂ : 1/4 < (145*M)*(1-p) := by
    have := mul_le_mul_of_nonneg_right (hm.trans (show 144*M+1 ≤ 145*M by linarith only [hM]))
      (sub_nonneg.mpr hp')
    linarith only [h₁,h,this]
  have h₃ : p^n * (1+n*(1-p)) ≤ 1 := by
    have ha := one_add_mul_le_pow (show -2 ≤ 1-p by linarith only [hp']) n
    refine (mul_le_mul_of_nonneg_left ha (pow_nonneg hp n)).trans ?_
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg hp (by linarith only [hp'])) (by nlinarith only [sq_nonneg (p-1)])
  have h₄ : p^n * ((n:ℝ)+1) ≤ 580*M := by
    have hq := pow_nonneg hp n
    have ha : p^n * (((n:ℝ)+1)*(1-p)) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (by nlinarith only [hp,hp']) hq).trans h₃
    have hb := mul_le_mul_of_nonneg_left h₂.le (mul_nonneg hq hn.le)
    have hd := mul_le_mul_of_nonneg_left ha (show 0 ≤ 145*M by positivity)
    nlinarith only [hb,hd]
  have h₅ : (p^n)^2 ≤ 625*(M/((n:ℝ)+1)) := by
    have ha : p^n ≤ 580*M/((n:ℝ)+1) := (le_div_iff₀ hn).mpr h₄
    have hb : (p^n)^2 ≤ p^n := by
      rw [sq]
      exact mul_le_of_le_one_left (pow_nonneg hp n) (pow_le_one₀ hp hp')
    refine hb.trans (ha.trans ?_)
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  refine ((le_abs_self _).trans (Real.abs_le_sqrt h₅)).trans_eq ?_
  rw [Real.sqrt_mul (by norm_num),show (625:ℝ) = 25^2 by norm_num,Real.sqrt_sq (by norm_num)]

theorem Step.hold [SigmaFinite (shadow k e)] (h : Step U k c) (hU : Decreasing U) (hl : 0 < l)
    (hM : 1 ≤ M) (hm : c * mass U l ≤ ENNReal.ofReal M) (he : ‖e‖ = 1) (n : ℕ) :
    path (shadow k e) n (below n (3*l)) ≤ ENNReal.ofReal (400 * √(M/((n:ℝ)+1))) := by
  have := shadow_null (k := k) (norm_ne_zero_iff.mp (he ▸ one_ne_zero))
  obtain ⟨m,hm',hb⟩ := h.escape hU hl (zero_le_one.trans hM) hm
  let p := (∫⁻ y, k y).toReal
  have hk := ne_top_of_le_ne_top ENNReal.one_ne_top h.total
  have hp : (∫⁻ y, k y) = ENNReal.ofReal p := (ENNReal.ofReal_toReal hk).symm
  have hp₀ : 0 ≤ p := ENNReal.toReal_nonneg
  have hp₁ : p ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h.total)
  have hs := Real.sqrt_nonneg (M/((n:ℝ)+1))
  rcases lt_or_ge (p^m) (3/4) with hc | hc
  · have hu : path (shadow k e) n univ = ENNReal.ofReal (p^n) := by
      have hh : shadow k e univ = ∫⁻ y, k y := by
        rw [← lintegral_one,lintegral_shadow h.measurable e measurable_const]
        simp only [mul_one]
      rw [Measure.pi_univ,Finset.prod_const,hh,hp,Finset.card_univ,Fintype.card_fin,
        ENNReal.ofReal_pow hp₀]
    refine (measure_mono (subset_univ _)).trans (hu.le.trans (ENNReal.ofReal_le_ofReal ?_))
    exact (power_decay hp₀ hp₁ hM hm' hc n).trans (mul_le_mul_of_nonneg_right (by norm_num) hs)
  · have ho : ENNReal.ofReal (1/12) ≤ path (shadow k e) m {z | 3*l ≤ pos z m} := by
      have ht := measure_add_measure_compl (μ := occupy k univ 0 m)
        (measurableSet_ball (x := (0:Space)) (ε := 6*l))
      rw [occupy_mass h.measurable,hp,← ENNReal.ofReal_pow hp₀] at ht
      have hh := (ENNReal.ofReal_le_ofReal hc).trans (ht.symm.le.trans
        (add_le_add hb (h.outward hl he m)))
      rw [show (3/4:ℝ) = 1/4+1/2 by norm_num,ENNReal.ofReal_add (by norm_num) (by norm_num),
        ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top] at hh
      refine (ENNReal.mul_le_mul_iff_right (a := 6) (by norm_num) (by norm_num)).mp ?_
      refine le_trans ?_ hh
      rw [show (6:ℝ≥0∞) = ENNReal.ofReal 6 by simp,← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    refine (persistence _ (h.shadow_symmetric e) (h.shadow_mass e) (by norm_num) ho n).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hn : (0:ℝ) < (n:ℝ)+1 := by positivity
    have hq : √(((m:ℝ)+1)/((n:ℝ)+1)) ≤ 13 * √(M/((n:ℝ)+1)) := by
      rw [show (13:ℝ) = √(13^2) from (Real.sqrt_sq (by norm_num)).symm,← Real.sqrt_mul (by norm_num)]
      refine Real.sqrt_le_sqrt ?_
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith only [hm',hM]) hn.le
    refine (mul_le_mul_of_nonneg_left hq (by norm_num)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk
end
