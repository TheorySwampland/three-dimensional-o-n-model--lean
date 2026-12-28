module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Forest.Count
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Two uses of the same level-set count in `crossover/cumulant.md` (6).
Integrating with unit weight assigns logarithmic costs to labels.
Integrating with the exponential derivative sums the spatial weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Forest

open MeasureTheory Set Real

variable {I : Type} {s u : Finset I} {f g : I → ℝ} {t a C : ℝ} {K : ℕ}

private def layer (s : Finset I) (f : I → ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ s, (Ioc 0 (f i)).indicator w t

private theorem layer_eq (s : Finset I) (f : I → ℝ) (w : ℝ → ℝ) (ht : 0 < t) :
    layer s f w t = ((s.filter fun i => t ≤ f i).card : ℝ) * w t := by
  simp only [layer, indicator, mem_Ioc, ht, true_and, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul]

private theorem layer_zero (s : Finset I) (f : I → ℝ) (w : ℝ → ℝ) (ht : ¬ 0 < t) :
    layer s f w t = 0 := by
  simp [layer, indicator, ht]

private theorem layers (s : Finset I) (f : I → ℝ) {w : ℝ → ℝ} (hw : Continuous w) :
    Integrable (layer s f w) ∧
    (∫ t, layer s f w t) = ∑ i ∈ s, ∫ t in Ioc 0 (f i), w t := by
  have hi (i : I) : Integrable ((Ioc 0 (f i)).indicator w) :=
    (hw.integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc
  refine ⟨integrable_finsetSum _ fun i _ => hi i,?_⟩
  unfold layer
  rw [integral_finsetSum _ (fun i _ => hi i)]
  exact Finset.sum_congr rfl fun _ _ => integral_indicator measurableSet_Ioc

private theorem integral_count (s : Finset I) (hf : ∀ i, 0 ≤ f i) :
    (∫ t, layer s f 1 t) = ∑ i ∈ s, f i := by
  rw [(layers s f (w := 1) continuous_const).2]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.one_apply, setIntegral_const, Real.volume_real_Ioc_of_le (hf i),
    sub_zero, smul_eq_mul, mul_one]

/-- One cost for each close root, plus a fraction of each label's cost. -/
theorem sum_of_count (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (h : ∀ t > 0, K * (s.filter fun i => t ≤ f i).card ≤
      K * (s.filter fun i => t ≤ g i).card + (u.filter fun i => t ≤ g i).card) :
    (K : ℝ) * ∑ i ∈ s, f i ≤ K * (∑ i ∈ s, g i) + ∑ i ∈ u, g i := by
  have hi (s : Finset I) (f : I → ℝ) := (layers s f (w := 1) continuous_const).1
  rw [← integral_count s hf, ← integral_count s hg, ← integral_count u hg,
    ← integral_const_mul, ← integral_const_mul, ← integral_add ((hi s g).const_mul _) (hi u g)]
  refine integral_mono ((hi s f).const_mul _) (((hi s g).const_mul _).add (hi u g)) fun t => ?_
  by_cases ht : 0 < t
  · simp only [layer_eq _ _ _ ht, Pi.one_apply, mul_one]
    exact_mod_cast h t ht
  simp only [layer_zero _ _ _ ht,mul_zero,add_zero,le_refl]

/-- A cubic tail is integrable against every exponential of rate below
three. The estimate includes the unit baseline at every site. -/
theorem sum_exp_of_count (hf : ∀ i, 0 ≤ f i) (ha : 0 ≤ a) (ha' : a < 3)
    (h : ∀ t > 0, ((s.filter fun i => t ≤ f i).card : ℝ) ≤ C * exp (-3*t)) :
    ∑ i ∈ s, exp (a * f i) ≤ s.card + C * a / (3-a) := by
  let w (t : ℝ) := exp (a*t) * a
  have hw : Continuous w := (continuous_const.mul continuous_id).rexp.mul continuous_const
  have he (i : I) : (∫ t in Ioc 0 (f i), w t) = exp (a * f i) - 1 := by
    have hd (t : ℝ) : HasDerivAt (fun x => exp (a*x)) (w t) t := by
      simpa only [w,mul_one] using ((hasDerivAt_id' t).const_mul a).exp
    rw [← intervalIntegral.integral_of_le (hf i),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        (hw.intervalIntegrable _ _), mul_zero,exp_zero]
  obtain ⟨hi,hh⟩ := layers s f hw
  simp only [he,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one] at hh
  have ha₀ := sub_neg.mpr ha'
  let H (t : ℝ) := C * a * exp ((a-3)*t)
  have hH : Integrable ((Ioi 0).indicator H) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr ((integrableOn_exp_mul_Ioi ha₀ 0).const_mul (C*a))
  have hle : (∫ t, layer s f w t) ≤ ∫ t, (Ioi 0).indicator H t := by
    refine integral_mono hi hH fun t => ?_
    by_cases ht : 0 < t
    · rw [layer_eq _ _ _ ht,indicator_of_mem (mem_Ioi.mpr ht)]
      refine (mul_le_mul_of_nonneg_right (h t ht)
        (mul_nonneg (exp_pos _).le ha)).trans_eq ?_
      unfold H
      rw [show (a-3)*t = -3*t + a*t by ring,exp_add]
      ring
    rw [layer_zero _ _ _ ht,indicator_of_notMem (mt mem_Ioi.mp ht)]
  rw [hh,integral_indicator measurableSet_Ioi,show H = _ from rfl, integral_const_mul,
    integral_exp_mul_Ioi ha₀, mul_zero,exp_zero] at hle
  rw [add_comm, ← sub_le_iff_le_add]
  exact hle.trans_eq (by rw [← neg_div_neg_eq (-1 : ℝ), neg_neg, neg_sub, one_div,div_eq_mul_inv])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Forest
end
