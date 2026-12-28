module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Estimate

/-!
# Even moments of signed magnetic windows

Only a bound on the quadratic form with absolute coefficients is needed.
The direction, center, finite support and signed weights can all vary
with the lattice spacing.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Scaling Filter
open scoped Topology

open MeasureTheory NonGaussian QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {Δ B : ℝ} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {D : Calibration}

namespace SmallWindow

theorem even_moment_le (hν : IsFreeBoundaryState betaChi ν)
    {Y : Finset Site} {c : Site → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hb : spinForm ν Y (fun y => |c y|) ≤ L)
    (i : Fin (2 : ℕ+).val) (k : ℕ) :
    (∫ σ, |∑ y ∈ Y, c y * (σ y).val i| ^ (2*k) ∂ν.toMeasure) ≤
      2 * (4 * Real.exp 1 * k) ^ k * L ^ k := by
  have hi := Mesh.input_of_free hν
  have hs : (∫ σ, weightedSpin Y c σ i ^ 2 ∂ν.toMeasure) ≤ Real.sqrt L ^ 2 := by
    rw [hi.symmetric.integral_weightedSpin_sq hi.reflected.stationary, Real.sq_sqrt hL]
    refine (div_le_div_of_nonneg_right ((spinForm_le_abs
      hi.positive.twoPoint_nonneg Y c).trans hb) (by positivity)).trans ?_
    exact div_le_self hL (by norm_num)
  have he (t : ℝ) : (∫ σ, Real.exp (t * weightedSpin Y c σ i) ∂ν.toMeasure) ≤
      Real.exp ((t * Real.sqrt L) ^ 2) := by
    simp only [weightedSpin_apply, Finset.mul_sum, ← mul_assoc]
    refine (hi.pressure i Y (fun y => t * c y)).trans (Real.exp_le_exp.mpr ?_)
    have eq : spinForm ν Y (fun y => |t * c y|) = t ^ 2 * spinForm ν Y (fun y => |c y|) := by
      simp only [spinForm, Finset.mul_sum, abs_mul]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [← sq_abs t]
      ring
    rw [eq, mul_pow, Real.sq_sqrt hL]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (sq_nonneg _))
      (by positivity)).trans ?_
    exact div_le_self (mul_nonneg (sq_nonneg _) hL) (by norm_num)
  have ht := even_integral_le_of_exp ν (continuous_weightedSpin_apply 2 Y c i)
    (Real.sqrt_nonneg _) hs he k
  rw [pow_mul (Real.sqrt L), Real.sq_sqrt hL] at ht
  simpa only [weightedSpin_apply, (even_two_mul k).pow_abs] using ht

end SmallWindow

/-- A single constant works at every radius down to one cell and for
each internal component, including signed weights and translated windows.
The term with both legs in the same cell is included in the estimate. -/
theorem small_window_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (k : ℕ) {d R : ℝ}
    (hd : Δ < d) (hd' : d < 1) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a : Spacing in atBot, ∀ u : ℝ, ∀ x : Site, ∀ Y : Finset Site,
      ∀ g : Site → ℝ, ∀ i : Fin 2, a.val ≤ u → u ≤ 1 → (∀ y ∈ Y, |g y| ≤ 1) →
      (∀ y ∈ Y, a.val * ‖y - x‖ ≤ R * u) →
      (∫ σ, |∑ y ∈ Y, a.val ^ 3 * (z a).val * g y * (σ y).val i| ^ (2*k) ∂ν.toMeasure)
        ≤ C * (u ^ (3 - d)) ^ (2*k) := by
  obtain ⟨L, hL, he⟩ := SmallWindow.spinForm_bound hν hS h hd (by linarith only [hd']) R
  refine ⟨max R (2 * (4 * Real.exp 1 * k) ^ k * L ^ k), hR.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [he] with a ha u x Y g i hu hu' hg hs
  have hb := SmallWindow.even_moment_le hν (mul_nonneg hL.le (sq_nonneg _))
    (ha u x Y g hu hu' hg hs) i k
  rw [mul_pow L, ← mul_assoc _ (L ^ k), ← pow_mul] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ((even_two_mul k).pow_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
