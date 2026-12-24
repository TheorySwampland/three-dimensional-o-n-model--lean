module

public import ONModel3D.StatisticalMechanics.Stiffness.Ward.Divergence
public import ONModel3D.StatisticalMechanics.Stiffness.Ward.Symbol

/-! Conservation of the twist symbols. In the midpoint convention the discrete
divergence of the kernel turns into the factors `sin (kᵢ/2)`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Vanish

open MeasureTheory Ward

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N} {F : Fin 3 → Fin 3 → Momentum → ℂ}

/-- The factor of one forward difference together with the midpoint phase. -/
theorem midpoint_difference (i j : Fin 3) (k : Momentum) :
    phase (midpoint i j) k - wave (Pi.single i 1) k * phase (midpoint i j) k =
      -2 * Complex.I * Complex.exp (Complex.I * (k j / 2 : ℝ)) * Real.sin (k i / 2) := by
  have hs : ∑ l, k l * midpoint i j l = k j / 2 - k i / 2 := by
    have h (l : Fin 3) : k l * midpoint i j l =
        k l * (Pi.single j 1 : Momentum) l / 2 - k l * (Pi.single i 1 : Momentum) l / 2 := by
      simp only [midpoint, Pi.div_apply, Pi.sub_apply, Pi.ofNat_apply]
      ring
    simp only [h, Finset.sum_sub_distrib, ← Finset.sum_div]
    simp [Pi.single_apply]
  have hp : phase (midpoint i j) k = Complex.exp (Complex.I * (k j / 2 : ℝ)) *
      Complex.exp (-(k i / 2 : ℝ) * Complex.I) := by
    rw [phase, hs, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hw : wave (Pi.single i 1) k = Complex.exp ((k i / 2 : ℝ) * Complex.I) *
      Complex.exp ((k i / 2 : ℝ) * Complex.I) := by
    rw [wave_single, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h₁ : Complex.exp ((k i / 2 : ℝ) * Complex.I) * Complex.exp (-(k i / 2 : ℝ) * Complex.I) =
      1 := by
    rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
  have h₂ : (Real.sin (k i / 2) : ℂ) = (Complex.exp (-(k i / 2 : ℝ) * Complex.I) -
      Complex.exp ((k i / 2 : ℝ) * Complex.I)) * Complex.I / 2 := by
    rw [Complex.ofReal_sin, Complex.sin]
  rw [hp, hw, h₂]
  linear_combination (-(Complex.exp (Complex.I * (k j / 2 : ℝ)) *
    Complex.exp ((k i / 2 : ℝ) * Complex.I))) * h₁ +
    Complex.exp (Complex.I * (k j / 2 : ℝ)) * (Complex.exp (-(k i / 2 : ℝ) * Complex.I) -
      Complex.exp ((k i / 2 : ℝ) * Complex.I)) * Complex.I_mul_I

/-- The twist symbols of a stationary Gibbs state are conserved. -/
theorem symbol_conserved (hν : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    (hT : T.adjoint = -T) (hF : ∀ i j, HasSymbol (twist β ν T T i j) (midpoint i j) (F i j))
    {k : Momentum} (hk : k ∈ interior zone) (h₀ : k ≠ 0) (j : Fin 3) :
    ∑ i, (Real.sin (k i / 2) : ℂ) * F i j k = 0 := by
  have hr := Reads.sum Finset.univ fun i => (reads_of_symbol (hF i j)).sub
    ((reads_of_symbol (hF i j)).shift (Pi.single i 1))
  have hz := eq_zero_of_integral hr.integrable (fun x => by
    rw [hr.value, twist_divergence_self hν hg hT j x, Complex.ofReal_zero, mul_zero]) hk
    (tendsto_finsetSum _ fun i _ => by
      have hc := (continuous_phase (midpoint i j)).continuousAt.mul
        (symbol_continuousAt (hF i j) hk h₀)
      exact hc.sub ((continuous_wave (Pi.single i 1)).continuousAt.mul hc))
  have he (i : Fin 3) : phase (midpoint i j) k * F i j k -
      wave (Pi.single i 1) k * (phase (midpoint i j) k * F i j k) =
        -2 * Complex.I * Complex.exp (Complex.I * (k j / 2 : ℝ)) *
          ((Real.sin (k i / 2) : ℂ) * F i j k) := by
    rw [← mul_assoc, ← sub_mul, midpoint_difference, mul_assoc]
  simp only [he, ← Finset.mul_sum] at hz
  exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero
    (mul_ne_zero (by norm_num) Complex.I_ne_zero) (Complex.exp_ne_zero _))

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Vanish
end
