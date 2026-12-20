module

public import ONModel3D.StatisticalMechanics.Prism.Sine
public import ONModel3D.StatisticalMechanics.Prism.Sampling.Transform

/-! Odd moments of a smoothed density, ising-ii/prism/sampling.md, lines
53–68. The sine estimate is used on real arguments, before forming any
entire extension of the limiting transform. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling

open Filter MeasureTheory
open scoped Topology

def halfIndex (k : ℕ) : ℝ := ((2*k+1 : ℕ) : ℝ) / 2

theorem halfIndex_pos (k : ℕ) : 0 < halfIndex k := by unfold halfIndex; positivity

theorem halfIndex_mono : Monotone halfIndex := by
  intro i j h
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by norm_num)

def wave (w : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ t : ℝ, (Real.sin (x * Real.exp (t/2)) : ℂ) * w t

def partialWave (w : ℝ → ℂ) (x : ℝ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range n, (-1 : ℂ)^k * (x : ℂ)^(2*k+1) / ((2*k+1).factorial:ℂ) *
    laplace w (halfIndex k)

variable {w : ℝ → ℂ} {n : ℕ}

theorem integrable_wave (hw : Continuous w) (hi : Integrable w) (x : ℝ) :
    Integrable (fun t : ℝ => (Real.sin (x * Real.exp (t/2)) : ℂ) * w t) := by
  refine hi.norm.mono' ?_ (Eventually.of_forall fun t => ?_)
  · have hc : Continuous fun t : ℝ => (Real.sin (x * Real.exp (t/2)) : ℂ) :=
      Complex.continuous_ofReal.comp (Real.continuous_sin.comp
        (continuous_const.mul (continuous_id.div_const (2:ℝ)).rexp))
    exact (hc.mul hw).aestronglyMeasurable
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)

theorem sinePartial_exp (n : ℕ) (x t : ℝ) (a : ℂ) :
    (sinePartial n (x * Real.exp (t/2)) : ℂ) * a =
    ∑ k ∈ Finset.range n, (-1:ℂ)^k * (x:ℂ)^(2*k+1) / ((2*k+1).factorial:ℂ) *
      (Complex.exp ((halfIndex k:ℂ) * t) * a) := by
  rw [sinePartial,Complex.ofReal_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  have he : Real.exp (t/2) ^ (2*k+1) = Real.exp (halfIndex k*t) := by
    rw [← Real.exp_natCast_mul,halfIndex]
    congr 1
    ring
  rw [mul_pow,he]
  push_cast
  ring

theorem integral_sinePartial (hm : Measurable w)
    (hi : Integrable (fun t => Real.exp (halfIndex n * |t|) * ‖w t‖)) (x : ℝ) :
    let f := fun t : ℝ => (sinePartial n (x * Real.exp (t/2)) : ℂ) * w t
    Integrable f ∧ (∫ t, f t) = partialWave w x n := by
  let c (k : ℕ) := (-1:ℂ)^k * (x:ℂ)^(2*k+1) / ((2*k+1).factorial:ℂ)
  let g (k : ℕ) (t : ℝ) := c k * (Complex.exp ((halfIndex k:ℂ) * t) * w t)
  have hg (k : ℕ) (hk : k ∈ Finset.range n) : Integrable (g k) := by
    have hkn : |(halfIndex k:ℂ).re| ≤ halfIndex n := by
      rw [Complex.ofReal_re,abs_of_pos (halfIndex_pos k)]
      exact halfIndex_mono (Finset.mem_range.mp hk).le
    exact (integrable_laplace_of_le hm hi hkn).const_mul _
  simp only [sinePartial_exp]
  refine ⟨integrable_finsetSum _ hg,?_⟩
  rw [integral_finsetSum _ hg]
  simp only [g,c,integral_const_mul,partialWave,laplace]

theorem wave_error (hw : Continuous w) (hi : Integrable w)
    (hp : Integrable (fun t => Real.exp (halfIndex n * |t|) * ‖w t‖)) (x : ℝ) :
    ‖wave w x - partialWave w x n‖ ≤
      |x|^(2*n+1) / ((2*n+1).factorial:ℝ) * ∫ t, Real.exp (halfIndex n * |t|) * ‖w t‖ := by
  obtain ⟨ht,he⟩ := integral_sinePartial hw.measurable hp x
  rw [wave,← he,← integral_sub (integrable_wave hw hi x) ht,← integral_const_mul]
  refine norm_integral_le_of_norm_le (hp.const_mul _) (Eventually.of_forall fun t => ?_)
  rw [← sub_mul,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (abs_sin_sub_sinePartial_le n _).trans ?_
  rw [abs_mul,abs_of_pos (Real.exp_pos _),mul_pow,← Real.exp_natCast_mul,
    div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ?_) (by positivity)) (by positivity)
  rw [halfIndex, mul_div_assoc', div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_abs_self t) (by positivity)) (by norm_num)

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling
end
