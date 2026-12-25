module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Triangle
public import ONModel3D.StatisticalMechanics.LeeYang.ExpIntegral

/-! The sign of the deficit of two pairings, traceaxis/exchange.md (1). The Rayleigh
inequality of the stable planar partition function holds at every real base source. A
window `x` of arbitrary signs is taken as the base source and the two nonnegative
windows as the causal directions, so no third derivative is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph

open MeasureTheory
open StatisticalMechanics.LeeYang (Axis mean prior signal
  hasSum_exp_integral beam_none)
open LayerBridge.Capacity (exchange continuous_exchange mean_const_mul)
open Product (table table_symm mean_labels_zero ray rays ray_causal tags_rays signal_plus value
  continuous_value labels continuous_labels admits_exchange)
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt (reading factors rayleigh_causal)

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {i j : Fin N} {u v : E → I} {J : E → ℝ}
  {f g : I → ℝ}

/-- One term of the exponential of a source in front of negative labels. -/
private theorem term_re (hij : i ≠ j) (x : I → ℝ) (K : List (I → ℝ)) (n : ℕ) :
    (∫ σ, (-Complex.I * value i j x σ) ^ n * ((-Complex.I) ^ K.length * labels i j 0 K σ *
      (Real.exp (exchange u v J σ) : ℂ)) ∂prior I N).re =
      if n = K.length then LeeYang.partition (exchange (N := N) u v J) *
        ((-1) ^ K.length * table u v J i j (Multiset.replicate K.length x) K) else 0 := by
  have hH := continuous_exchange (u := u) (v := v) (J := J) N
  have he (σ : I → Spin N) : (-Complex.I * value i j x σ) ^ n * ((-Complex.I) ^ K.length *
      labels i j 0 K σ * (Real.exp (exchange u v J σ) : ℂ)) =
      ((-Complex.I) ^ (n + K.length) * labels i j (Multiset.replicate n x) K σ) *
        (Real.exp (exchange u v J σ) : ℂ) := by
    simp only [labels, Multiset.map_replicate, Multiset.prod_replicate, Multiset.map_zero,
      Multiset.prod_zero, one_mul, mul_pow, pow_add]
    ring
  have hc : Continuous fun σ : I → Spin N => ((-Complex.I) ^ (n + K.length) *
      labels i j (Multiset.replicate n x) K σ) * (Real.exp (exchange u v J σ) : ℂ) :=
    (continuous_const.mul (continuous_labels i j _ _)).mul
      (Complex.continuous_ofReal.comp hH.rexp)
  have hi := integral_re (hc.integrable_of_hasCompactSupport (μ := prior I N) (.of_compactSpace _))
  simp only [he]
  have hm : (∫ σ, ((-Complex.I) ^ (n + K.length) * labels i j (Multiset.replicate n x) K σ) *
      (Real.exp (exchange u v J σ) : ℂ) ∂prior I N).re = LeeYang.partition (exchange (N := N) u v J) *
        mean (exchange u v J) (fun σ => ((-Complex.I) ^ (n + K.length) *
          labels i j (Multiset.replicate n x) K σ).re) := by
    rw [mean, mul_div_cancel₀ _ (LeeYang.partition_pos hH).ne']
    refine hi.symm.trans (integral_congr_ae (.of_forall fun σ => ?_))
    exact Complex.re_mul_ofReal _ _
  rw [hm]
  split_ifs with h
  · subst h
    have hs : (-Complex.I) ^ (K.length + K.length) = (((-1) ^ K.length : ℝ) : ℂ) := by
      rw [← two_mul, pow_mul, neg_sq, Complex.I_sq]
      push_cast
      rfl
    simp only [hs, Complex.re_ofReal_mul, mean_const_mul]
    rfl
  · rw [mean_labels_zero hij (by simpa using h), mul_zero]

/-- Negative labels under a positive source; only the balanced term remains. -/
theorem reading_source (hij : i ≠ j) (x : I → ℝ) (K : List (I → ℝ)) :
    reading (exchange u v J) i [] (ray i j 1 x) (rays i j [] K) =
      (-1) ^ K.length / K.length.factorial *
        table u v J i j (Multiset.replicate K.length x) K := by
  have hH := continuous_exchange (u := u) (v := v) (J := J) N
  have hZ := LeeYang.partition_pos hH
  have hW : Continuous fun σ : I → Spin N => (-Complex.I) ^ K.length * labels i j 0 K σ *
      (Real.exp (exchange u v J σ) : ℂ) :=
    (continuous_const.mul (continuous_labels i j _ _)).mul
      (Complex.continuous_ofReal.comp hH.rexp)
  have hV : Continuous fun σ : I → Spin N => -Complex.I * value i j x σ :=
    continuous_const.mul (continuous_value i j x)
  have hs := Complex.hasSum_re (hasSum_exp_integral (prior I N) hW hV 1)
  have ht (n : ℕ) : ((((1 : ℝ) ^ n / n.factorial : ℝ) : ℂ) *
      ∫ σ, (-Complex.I * value i j x σ) ^ n * ((-Complex.I) ^ K.length * labels i j 0 K σ *
        (Real.exp (exchange u v J σ) : ℂ)) ∂prior I N).re =
      if n = K.length then (K.length.factorial : ℝ)⁻¹ * (LeeYang.partition (exchange (N := N) u v J) *
        ((-1) ^ K.length * table u v J i j (Multiset.replicate K.length x) K)) else 0 := by
    rw [Complex.re_ofReal_mul, term_re hij, one_pow, one_div]
    split_ifs with h
    · rw [h]
    · rw [mul_zero]
  simp only [ht] at hs
  have hu := hs.unique (hasSum_ite_eq K.length _)
  have hc : Continuous fun σ : I → Spin N =>
      Complex.exp (((1 : ℝ) : ℂ) * (-Complex.I * value i j x σ)) *
        ((-Complex.I) ^ K.length * labels i j 0 K σ * (Real.exp (exchange u v J σ) : ℂ)) :=
    (Complex.continuous_exp.comp (continuous_const.mul hV)).mul hW
  have hi := integral_re (hc.integrable_of_hasCompactSupport (μ := prior I N) (.of_compactSpace _))
  rw [reading, mean, div_eq_iff hZ.ne']
  refine Eq.trans ?_ ((hi.trans hu).trans (by ring))
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have ht := tags_rays hij [] K σ
  simp only [List.length_nil, zero_add, Multiset.coe_nil] at ht
  simp only [factors, List.map_nil, List.prod_nil, one_mul, ht, signal_plus hij,
    Complex.ofReal_one]
  rw [← Complex.re_mul_ofReal]
  exact congrArg Complex.re (by ring)

/-- The deficit at a window `x` of arbitrary signs, traceaxis/exchange.md (1). For `0 ≤ x` this
is the sign of `S x f g` on nonnegative windows. -/
theorem deficit_nonneg (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (x : I → ℝ) (hf : 0 ≤ f) (hg : 0 ≤ g) :
    0 ≤ deficit u v J i j x f g := by
  rcases isEmpty_or_nonempty I with hI | hI
  · obtain rfl : x = 0 := Subsingleton.elim _ _
    obtain rfl : f = 0 := Subsingleton.elim _ _
    have hz (P : Multiset (I → ℝ)) : table u v J i j P (0 ::ₘ 0) = 0 := by
      simp [table, labels, value, mean]
    have hz' : table u v J i j {0, 0} {0, g} = 0 := by simp [table, labels, value, mean]
    rw [deficit, hz', two, two]
    simp [table, labels, value, mean]
  have h := rayleigh_causal (l := []) (k := []) (admits_exchange i u v hJ)
    (v := ray i j 1 x) (by simp [ray, beam_none]) (ray_causal hij hf (s := -1) (by simp))
    (ray_causal hij hg (s := -1) (by simp)) (by simp) (by simp)
  have h0 := reading_source (u := u) (v := v) (J := J) hij x []
  have h1 (f : I → ℝ) := reading_source (u := u) (v := v) (J := J) hij x [f]
  have h2 := reading_source (u := u) (v := v) (J := J) hij x [f, g]
  simp only [rays, List.map_nil, List.nil_append, List.map_cons, List.length_nil, List.length_cons,
    zero_add] at h0 h1 h2
  rw [h2, h0, h1, h1] at h
  have hone : table u v J i j 0 0 = 1 := by
    have hZ := LeeYang.partition_pos (continuous_exchange (u := u) (v := v) (J := J) N)
    simp only [table, labels, Multiset.map_zero, Multiset.prod_zero, mul_one, Complex.one_re, mean,
      one_mul]
    exact div_self hZ.ne'
  norm_num [Nat.factorial, Multiset.replicate_succ, hone] at h
  rw [deficit, two, two]
  simp only [Multiset.insert_eq_cons]
  have hl : (([f, g] : List (I → ℝ)) : Multiset (I → ℝ)) = f ::ₘ {g} := rfl
  rw [hl] at h
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph
end
