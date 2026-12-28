module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Strip.Kernel

/-!
# A finite coefficient estimate for approximate angular data

A small jump between two charts costs only its size. No continuity
across a chart seam is required.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Filter Set Metric
open scoped Topology

namespace Harmonic

open MeasureTheory

variable {f : ℝ → ℂ} {m : ℕ} {D ε δ η x : ℝ}

/-- Lipschitz control in chordal distance, up to the vertical seam error. -/
def Variation (f : ℝ → ℂ) (D ε : ℝ) : Prop :=
  ∀ x t : ℝ, ‖f t - f x‖ ≤ D * ‖wave 1 (t-x) - 1‖ + ε

private theorem kernel_tail (hδ : 0 < δ) (m : ℕ) (x t : ℝ) :
    ‖wave 1 (t-x) - 1‖ * kernel m x t ≤ δ * kernel m x t + 4 / δ := by
  let u := ‖wave 1 (t-x) - 1‖
  have hu : 0 ≤ u := norm_nonneg _
  have hk := kernel_nonneg m x t
  rcases le_total u δ with h | h
  · exact (mul_le_mul_of_nonneg_right h hk).trans (le_add_of_nonneg_right (by positivity))
  refine le_add_of_nonneg_of_le (mul_nonneg hδ.le hk) ?_
  rw [le_div_iff₀ hδ]
  change u * kernel m x t * δ ≤ 4
  exact (mul_le_mul_of_nonneg_left h (mul_nonneg hu hk)).trans
    ((show u * kernel m x t * u = u^2 * kernel m x t by ring).trans_le (kernel_chord ..))

theorem Variation.error (hv : Variation f D ε) (hf : Integrable f angles) (hD : 0 ≤ D)
    (hδ : 0 < δ) (m : ℕ) (x : ℝ) :
    ‖(∫ t, f t * (kernel m x t : ℂ) ∂angles) - f x * m‖ ≤
      (D * δ + ε) * m + D * (4 / δ) := by
  have hm : (∫ t, f x * (kernel m x t : ℂ) ∂angles) = f x * m := by
    rw [integral_const_mul, integral_complex_ofReal, mass_kernel, Complex.ofReal_natCast]
  have hi := kernel_integrable hf m x
  have hj := kernel_integrable (integrable_const (μ := angles) (f x)) m x
  rw [← hm, ← integral_sub hi hj]
  have hk := integrable_angles (kernel_continuous m x)
  have hu := (hk.const_mul (D*δ + ε)).add (integrable_const (D * (4 / δ)))
  refine (norm_integral_le_integral_norm _).trans ((integral_mono (hi.sub hj).norm hu ?_).trans_eq ?_)
  · intro t
    change ‖f t * (kernel m x t : ℂ) - f x * (kernel m x t : ℂ)‖ ≤
      (D*δ + ε) * kernel m x t + D * (4 / δ)
    rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (kernel_nonneg ..)]
    refine (mul_le_mul_of_nonneg_right (hv x t) (kernel_nonneg ..)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left (kernel_tail hδ m x t) hD]
  · simp only [Pi.add_apply]
    rw [integral_add (hk.const_mul _) (integrable_const _), integral_const_mul, mass_kernel,
      integral_const, probReal_univ, one_smul]

private theorem short_sum (hf : Integrable f angles) (x : ℝ)
    (hc : ∀ k : ℤ, |k| ≤ (m : ℤ) → ‖coeff f k‖ ≤ η) :
    ‖∫ t, f t * (kernel m x t : ℂ) ∂angles‖ ≤ (m : ℝ) * (m * η) := by
  rw [integral_kernel hf]
  have h (i : ℕ) (hi : i ∈ Finset.range m) :
      ‖∑ j ∈ Finset.range m, wave ((j : ℤ)-i) x * coeff f ((j : ℤ)-i)‖ ≤ (m : ℝ) * η := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => η) (fun j hj => ?_)).trans_eq (by simp)
    rw [norm_mul, wave_norm, one_mul]
    apply hc
    rw [abs_le]
    have := Finset.mem_range.mp hi
    have := Finset.mem_range.mp hj
    omega
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum h).trans_eq (by simp))

theorem Variation.bound (hv : Variation f D ε) (hf : Integrable f angles) (hD : 0 ≤ D)
    (hδ : 0 < δ) (hm : 0 < m) (x : ℝ)
    (hc : ∀ k : ℤ, |k| ≤ (m : ℤ) → ‖coeff f k‖ ≤ η) :
    ‖f x‖ ≤ D*δ + ε + D*(4/δ)/m + m*η := by
  have hp : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  apply le_of_mul_le_mul_right _ hp
  rw [add_mul, add_mul, div_mul_cancel₀ _ hp.ne', ← Complex.norm_natCast m, ← norm_mul]
  refine (norm_le_norm_sub_add _ (∫ t, f t * (kernel m x t : ℂ) ∂angles)).trans ?_
  rw [norm_sub_rev, Complex.norm_natCast, mul_comm ((m : ℝ) * η)]
  exact add_le_add (hv.error hf hD hδ m x) (short_sum hf x hc)

end Harmonic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
