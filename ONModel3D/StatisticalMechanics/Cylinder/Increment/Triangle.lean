module

public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Cosine

/-! The Fourier coefficients of the one-dimensional Fejér kernel count overlapping intervals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment

open MeasureTheory Filter
open Shape (widths)
open Angular (gap step)
open Direction (layerMean)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ A : ℝ} {j k : ℕ}

open Stiffness.Spectrum

variable {m n : ℕ} {a b : ℕ →₀ ℝ}

open Set

theorem cosine_cross (a b n : ℕ) :
    (∫ t in Icc (-Real.pi) Real.pi,
      Real.cos ((((a : ℤ) - b : ℤ) : ℝ) * t) * Real.cos (n * t)) =
    (if a+n = b then Real.pi else 0) + (if b+n = a then Real.pi else 0) := by
  have h (z : ℤ) : IntegrableOn (fun t => Real.cos ((z : ℝ) * t)) (Icc (-Real.pi) Real.pi) :=
    Continuous.integrableOn_Icc (by fun_prop)
  have he (t : ℝ) : Real.cos ((((a : ℤ) - b : ℤ) : ℝ) * t) * Real.cos (n * t) =
      (Real.cos ((((a : ℤ) - b + n : ℤ) : ℝ) * t) +
       Real.cos ((((a : ℤ) - b - n : ℤ) : ℝ) * t)) / 2 := by
    rw [cos_product]
    push_cast
    simp only [add_mul,sub_mul]
  simp_rw [he]
  rw [integral_div, integral_add (h _) (h _), integral_cosine,integral_cosine]
  simp only [show ((a : ℤ) - b + n = 0) = (a+n=b) by apply propext; omega,
    show ((a : ℤ) - b - n = 0) = (b+n=a) by apply propext; omega]
  split_ifs <;> ring

theorem offset_sum (m n : ℕ) :
    (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, if a+n = b then Real.pi else 0) =
      ((m-n : ℕ) : ℝ) * Real.pi := by
  have he : (Finset.range m).filter (fun a => a+n ∈ Finset.range m) = Finset.range (m-n) := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  simp only [Finset.sum_ite_eq]
  rw [← Finset.sum_filter, he, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem mode_cosine (m n : ℕ) :
    (∫ t in Icc (-Real.pi) Real.pi, mode m t * Real.cos (n * t)) =
    2 * Real.pi * ((m-n : ℕ) : ℝ) := by
  have hi (a b : ℕ) : IntegrableOn (fun t =>
      Real.cos ((((a : ℤ) - b : ℤ) : ℝ) * t) * Real.cos (n * t)) (Icc (-Real.pi) Real.pi) :=
    Continuous.integrableOn_Icc (by fun_prop)
  simp only [mode_eq,Finset.sum_mul]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi a b]
  simp only [integral_finsetSum _ fun b _ => hi _ b, cosine_cross, Finset.sum_add_distrib]
  rw [offset_sum,Finset.sum_comm,offset_sum]
  ring

theorem triangle_nonneg (ha : ∀ θ, 0 ≤ wave a θ) (m : ℕ) :
    0 ≤ form (fun i => ((m-i : ℕ) : ℝ)) a := by
  have hi (n : ℕ) : IntegrableOn (fun t =>
      a n * (mode m t * Real.cos (n * t))) (Icc (-Real.pi) Real.pi) :=
    Continuous.integrableOn_Icc (continuous_const.mul ((continuous_mode _).mul (by fun_prop)))
  have h : 0 ≤ ∫ t in Icc (-Real.pi) Real.pi, mode m t * wave a t :=
    integral_nonneg fun t => mul_nonneg (mode_nonneg m t) (ha t)
  have he (t : ℝ) : mode m t * wave a t =
      ∑ n ∈ a.support, a n * (mode m t * Real.cos (n * t)) := by
    rw [wave_eq,form_eq,Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => mul_left_comm _ _ _
  simp_rw [he] at h
  rw [integral_finsetSum _ fun n _ => hi n] at h
  simp only [integral_const_mul, mode_cosine] at h
  apply nonneg_of_mul_nonneg_right _ (show 0 < 2 * Real.pi by positivity)
  rw [form_eq,Finset.mul_sum]
  refine h.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  exact mul_left_comm _ _ _

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment
end
