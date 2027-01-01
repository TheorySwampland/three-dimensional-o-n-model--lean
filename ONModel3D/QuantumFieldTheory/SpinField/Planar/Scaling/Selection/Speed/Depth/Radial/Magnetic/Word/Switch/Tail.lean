module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Switch.Weight

/-! Remove the base density from the determinant by paying a high power of its deviation from one on the exceptional set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Switch

open Finset WordJet
open Magnetic.Word.Cross (Push)
open scoped Classical

variable {Y I J Ω : Type} [Fintype Y] [Fintype I] [Fintype J] [Fintype Ω]
    {δ T K : ℝ} {d : ℕ}

def loss (d : ℕ) (x : ℝ) := |2*(x-1)|^d

theorem loss_nonneg (d : ℕ) (b : ℝ) : 0 ≤ loss d b := pow_nonneg (abs_nonneg _) _

theorem divide (d : ℕ) (z b : ℝ) :
    |z| ≤ 2*|z*b| + loss d b * |z| := by
  by_cases h : 1 ≤ 2*|b|
  · rw [abs_mul,mul_left_comm]
    exact le_add_of_le_of_nonneg (le_mul_of_one_le_right (abs_nonneg _) h)
      (mul_nonneg (loss_nonneg ..) (abs_nonneg _))
  have he : 1 ≤ |2*(b-1)| := by
    have := le_abs_self b
    exact (by linarith : (1:ℝ) ≤ -(2*(b-1))).trans (neg_le_abs _)
  exact le_add_of_nonneg_of_le (by positivity)
    (le_mul_of_one_le_left (abs_nonneg z) (one_le_pow₀ he))

theorem tail {u a b : Ω → ℝ} (ht : 0 < T) (hu : ∀ x, 0 ≤ u x)
    (ha : size u a 2 ≤ K)
    (hb : ∑ x, u x * loss d (b x)^2 ≤ δ) :
    ∑ x, loss d (b x) * |u x * a x| ≤ T⁻¹*K + T*δ := by
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left ha (inv_pos.mpr ht).le)
    (mul_le_mul_of_nonneg_left hb ht.le))
  rw [size,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [abs_mul,abs_of_nonneg (hu x),mul_left_comm,mul_left_comm T⁻¹,mul_left_comm T,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hu x)
  have h := TreeJet.weighted_square ht |a x| (loss d (b x))
  linarith only [h,mul_nonneg (abs_nonneg (a x)) (loss_nonneg d (b x))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Switch
end
