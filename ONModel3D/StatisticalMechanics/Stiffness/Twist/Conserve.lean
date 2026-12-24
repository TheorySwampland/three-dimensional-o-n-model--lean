module

public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Midpoint

/-! Conservation of the current in momentum space. Local rotations of the state
make the lattice divergence of the twist kernel vanish. A cutoff only adds its
own increments, which disappear in the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness

open Filter MeasureTheory
open scoped ComplexConjugate Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T S : SpinSpace N →L[ℝ] SpinSpace N} {k : Momentum}

namespace Twist

theorem summable_support {f : Site → ℝ} (hf : f.support.Finite) (k : Momentum) :
    Summable fun x => (f x : ℂ) * wave k x :=
  summable_of_hasFiniteSupport (hf.subset fun x hx h =>
    hx (by simp only [h, Complex.ofReal_zero, zero_mul]))

/-- The error from the increments of the averaging cutoff tends to zero. -/
theorem tendsto_increment {K : Site → ℝ} {C : ℝ} (h : IsTame K C) (v : Dir) (k : Momentum) :
    Tendsto (fun n => ∑' x, (((fejer n (x + vec v) - fejer n x) * K (x + vec v) : ℝ) : ℂ) * wave k x)
      atTop (𝓝 0) := by
  have h0 : (∑' _ : Site, (0:ℂ)) = 0 := tsum_zero
  rw [← h0]
  refine tendsto_tsum_of_dominated_convergence (bound := fun x => 72 * C * (weight x ^ 4)⁻¹)
    (summable_inv_four.mul_left _) (fun x => ?_) (.of_forall fun n x => ?_)
  · have h1 := ((tendsto_fejer (x + vec v)).sub (tendsto_fejer x)).mul_const (K (x + vec v))
    rw [sub_self, zero_mul] at h1
    have h2 := ((Complex.continuous_ofReal.tendsto _).comp h1).mul_const (wave k x)
    simpa only [Function.comp_def, Complex.ofReal_zero, zero_mul] using h2
  · have hw := weight_pos x
    rw [norm_mul, norm_wave, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have hK : |K (x + vec v)| ≤ 8 * C / weight x ^ 3 := by
      rw [le_div_iff₀ (pow_pos hw 3)]
      have h1 := pow_le_pow_left₀ hw.le (weight_le_step v x) 3
      have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (K (x + vec v)))
      linarith only [h2, h.decay (x + vec v)]
    refine (mul_le_mul (fejer_step n v x) hK (abs_nonneg _) (by positivity)).trans_eq ?_
    field_simp
    ring

/-- The transform of a conserved family of kernels is annihilated by the phase increments. -/
theorem sum_slope_limit {K : Fin 3 → Site → ℝ} {C : Fin 3 → ℝ} (h : ∀ i, IsTame (K i) (C i))
    (hc : ∀ x, ∑ i, (K i x - K i (x + Pi.single i 1)) = 0) (hk : k ∈ zone) (h0 : k ≠ 0) :
    ∑ i, slope k (i,i) * limit (K i) k = 0 := by
  have hv (i : Fin 3) : vec (i,i) = Pi.single i 1 := ite_eq_left rfl
  have hf (n : ℕ) (i : Fin 3) : (fun x => fejer n x * K i x).support.Finite :=
    (fejer_support n).subset fun x hx h => hx (by simp only [h, zero_mul])
  have hg (n : ℕ) (i : Fin 3) :
      (fun x => (fejer n (x + vec (i,i)) - fejer n x) * K i (x + vec (i,i))).support.Finite :=
    (support_shift (fejer_support n) (i,i)).subset fun x hx h => hx (by simp only [h, zero_mul])
  have hp (n : ℕ) (i : Fin 3) :
      (fun x => fejer n x * (K i (x + vec (i,i)) - K i x)).support.Finite :=
    (fejer_support n).subset fun x hx h => hx (by simp only [h, zero_mul])
  have he (n : ℕ) : ∑ i, slope k (i,i) * transform (K i) (fejer n) k =
      ∑ i, ∑' x, (((fejer n (x + vec (i,i)) - fejer n x) * K i (x + vec (i,i)) : ℝ) : ℂ) * wave k x := by
    have h1 (i : Fin 3) : slope k (i,i) * transform (K i) (fejer n) k =
        ∑' x, (((fejer n (x + vec (i,i)) - fejer n x) * K i (x + vec (i,i)) : ℝ) : ℂ) * wave k x +
          ∑' x, ((fejer n x * (K i (x + vec (i,i)) - K i x) : ℝ) : ℂ) * wave k x := by
      rw [transform, ← tsum_shift (hf n i) k (i,i),
        ← (summable_support (hg n i) k).tsum_add (summable_support (hp n i) k)]
      refine tsum_congr fun x => ?_
      push_cast
      ring
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib,
      ← Summable.tsum_finsetSum fun i _ => summable_support (hp n i) k]
    convert add_zero _
    refine (tsum_congr fun x => ?_).trans tsum_zero
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.mul_sum]
    have h2 : ∑ i, (K i (x + vec (i,i)) - K i x) = 0 := by
      have := hc x
      rw [← neg_eq_zero, ← Finset.sum_neg_distrib] at this
      simpa only [neg_sub, hv] using this
    rw [h2, mul_zero, Complex.ofReal_zero, zero_mul]
  have h1 : Tendsto (fun n => ∑ i, slope k (i,i) * transform (K i) (fejer n) k) atTop
      (𝓝 (∑ i, slope k (i,i) * limit (K i) k)) :=
    tendsto_finsetSum _ fun i _ => (tendsto_fejer_transform (h i) hk h0).const_mul _
  have h2 : Tendsto (fun n => ∑ i, slope k (i,i) * transform (K i) (fejer n) k) atTop
      (𝓝 (∑ _i : Fin 3, (0:ℂ))) := by
    simp only [he]
    exact tendsto_finsetSum _ fun i _ => tendsto_increment (h i) (i,i) k
  rw [tendsto_nhds_unique h1 h2, Finset.sum_const_zero]

end Twist

/-- The symbols are transverse to the vector of half-angle sines at every nonzero momentum. -/
theorem twistSymbol_conserved (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T)
    (hS : S.adjoint = -S) (hk : k ∈ zone) (h0 : k ≠ 0) (j : Fin 3) :
    ∑ i, ((Real.sin (k i / 2) : ℝ) : ℂ) * twistSymbol β ν T S i j k = 0 := by
  choose C B h _ using fun i => Twist.twist_estimates hβ hν hT hS i j
  have hs := Twist.sum_slope_limit h (Ward.twist_conserved hβ hν hT hS j) hk h0
  have he (i : Fin 3) : ((Real.sin (k i / 2) : ℝ) : ℂ) * twistSymbol β ν T S i j k =
      Twist.half j k / (2 * Complex.I) *
        (Twist.slope k (i,i) * Twist.limit (twist β ν T S i j) k) := by
    rw [twistSymbol, Twist.symbol, Twist.phase_midpoint]
    linear_combination (Twist.half j k * Twist.limit (twist β ν T S i j) k) * Twist.sin_mul_half i k
  simp only [he]
  rw [← Finset.mul_sum, hs, mul_zero]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness
end
