module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Tensor.Definition

/-! One Gaussian column in every slot, with its scalar majorant. The
same latent direction produces a potentially different vector in each
slot. Rotating the latent directions rotates all these vectors together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Tensor

open Finset Function Large.Wick
open Stiffness.Predict (dot read lifted lift avg rms state Bessel Fits coordinate)
open scoped ComplexConjugate

variable {τ κ Ω : Type*} [Fintype κ]

structure Column (τ κ : Type*) [Fintype κ] where
  radius : τ → ℝ
  map : τ → Matrix κ κ ℝ
  nonneg : ∀ a, 0 ≤ radius a
  bound : ∀ a (f : κ → ℝ), ∑ k, (∑ j, map a k j * f j)^2 ≤ radius a ^ 2 * ∑ j, f j ^ 2

namespace Column

variable (y : Column τ κ) {f : κ → ℝ}

def image (f : κ → ℝ) (a : τ) (k : κ) := ∑ j, y.map a k j * f j

theorem image_le (hf : ∑ k, f k ^ 2 ≤ 1) (a : τ) :
    ∑ k, y.image f a k ^ 2 ≤ y.radius a ^ 2 :=
  (y.bound a f).trans (mul_le_of_le_one_right (sq_nonneg _) hf)

theorem entry_le (hf : ∑ k, f k ^ 2 ≤ 1) (a : τ) (k : κ) :
    |y.image f a k| ≤ y.radius a := by
  have h := (single_le_sum (f := fun k => y.image f a k ^ 2)
    (fun k _ => sq_nonneg _) (mem_univ k)).trans (y.image_le hf a)
  exact (sq_le_sq.mp h).trans_eq (abs_of_nonneg (y.nonneg a))

theorem abs_read {x : τ → κ → ℝ} (hx : ∀ a k, |x a k| ≤ 1)
    (hf : ∑ k, f k ^ 2 ≤ 1) (a : τ) :
    |read x (y.image f) a| ≤ y.radius a * Fintype.card κ := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (y.radius a) fun k _ => ?_).trans_eq
    (by simp [mul_comm]))
  rw [abs_mul]
  exact (mul_le_mul (hx a k) (y.entry_le hf a k) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem image_linear (c s : ℝ) (f g : κ → ℝ) (a : τ) (k : κ) :
    y.image (fun m => c*f m + s*g m) a k = c*y.image f a k + s*y.image g a k := by
  simp only [image, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun m _ => by ring

theorem read_linear (x : τ → κ → ℝ) (c s : ℝ) (f g : κ → ℝ) (a : τ) :
    read x (y.image (fun m => c*f m + s*g m)) a =
      c * read x (y.image f) a + s * read x (y.image g) a := by
  simp only [Stiffness.Predict.read, image_linear, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by ring

theorem image_single [DecidableEq κ] (a : τ) (k j : κ) :
    y.image (Pi.single j 1) a k = y.map a k j := by
  simp [image, Pi.single_apply]

end Column

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Tensor
end
