module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Strip.Mean
import Mathlib.Algebra.Ring.GeomSum

/-!
# A finite Fejér kernel on the angular circle

Keep the mass equal to the number of terms. The square of the chord
times the kernel is bounded by four independently of that number.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Filter Set Metric
open scoped Topology

namespace Harmonic

open MeasureTheory
open scoped ComplexConjugate

theorem wave_pow (k : ℕ) (x : ℝ) : wave k x = wave 1 x ^ k := by
  simp only [wave, Int.cast_natCast, Int.cast_one, ← Complex.exp_natCast_mul]
  congr 1
  ring

def kernel (m : ℕ) (x t : ℝ) : ℝ :=
  ‖∑ k ∈ Finset.range m, wave (k : ℤ) (t-x)‖^2

theorem kernel_nonneg (m : ℕ) (x t : ℝ) : 0 ≤ kernel m x t := sq_nonneg _

theorem kernel_continuous (m : ℕ) (x : ℝ) : Continuous (kernel m x) :=
  (continuous_finsetSum _ (fun _ _ =>
    (wave_continuous _).comp (continuous_id.sub continuous_const))).norm.pow _

theorem kernel_bound (m : ℕ) (x t : ℝ) : kernel m x t ≤ (m : ℝ)^2 := by
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  simp [wave_norm]

theorem kernel_chord (m : ℕ) (x t : ℝ) :
    ‖wave 1 (t-x) - 1‖^2 * kernel m x t ≤ 4 := by
  simp only [kernel, wave_pow, ← mul_pow, ← norm_mul, mul_geom_sum]
  have h := norm_sub_le (wave 1 (t-x)^m) 1
  rw [norm_pow, wave_norm, one_pow, norm_one] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by norm_num)

theorem kernel_sum (m : ℕ) (x t : ℝ) :
    (kernel m x t : ℂ) =
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
        wave ((j : ℤ)-i) x * wave (-((j : ℤ)-i)) t := by
  rw [kernel, Complex.sq_norm, ← Complex.mul_conj, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← wave_neg, ← wave_add, wave_translate, show (i : ℤ) + -j = -((j : ℤ)-i) by ring,
    neg_neg, mul_comm]

variable {f : ℝ → ℂ}

theorem kernel_integrable (hf : Integrable f angles) (m : ℕ) (x : ℝ) :
    Integrable (fun t => f t * (kernel m x t : ℂ)) angles := by
  apply hf.mul_bdd (Complex.continuous_ofReal.comp (kernel_continuous m x)).aestronglyMeasurable
    (c := (m : ℝ)^2)
  exact Eventually.of_forall fun t => by
    rw [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg ..)]
    exact kernel_bound m x t

theorem integral_kernel (hf : Integrable f angles) (m : ℕ) (x : ℝ) :
    (∫ t, f t * (kernel m x t : ℂ) ∂angles) =
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
        wave ((j : ℤ)-i) x * coeff f ((j : ℤ)-i) := by
  have hi (i j : ℕ) : Integrable
      (fun t => wave ((j : ℤ)-i) x * (f t * wave (-((j : ℤ)-i)) t)) angles :=
    (integrable_twist hf _).const_mul _
  simp only [kernel_sum, Finset.mul_sum, mul_left_comm (f _)]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  exact Finset.sum_congr rfl fun _ _ => integral_const_mul _ _

theorem mass_kernel (m : ℕ) (x : ℝ) : ∫ t, kernel m x t ∂angles = m := by
  have h := integral_kernel (integrable_angles (wave_continuous 0)) m x
  have hs (i : ℕ) (hi : i ∈ Finset.range m) :
      (∑ j ∈ Finset.range m, wave ((j : ℤ)-i) x * coeff (wave 0) ((j : ℤ)-i)) = 1 := by
    rw [Finset.sum_eq_single_of_mem i hi]
    · simp [coeff_wave]
    intro j _ hj
    have hj' : (0 : ℤ) ≠ j - (i : ℤ) := by omega
    simp [coeff_wave, hj']
  rw [Finset.sum_congr rfl hs, Finset.sum_const, Finset.card_range] at h
  apply Complex.ofReal_injective
  simpa only [wave_zero, one_mul, integral_complex_ofReal, Complex.ofReal_natCast, nsmul_eq_mul,
    mul_one] using h

end Harmonic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
