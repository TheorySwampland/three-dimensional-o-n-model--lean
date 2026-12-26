module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Gaussian.Coordinate

/-! The derivative of the damping term contributes the on-site block to the
precision operator. Applying its inverse leaves the derivatives of the original test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Gaussian

open Stiffness Large.Wick Finset Function
open Stiffness.Predict (tensor)

variable {V κ : Type*} [Fintype V] [Fintype κ] [DecidableEq V] [DecidableEq κ]
  {J : V → V → ℝ} {d : V → ℝ} {B : V → Matrix κ κ ℝ} {G : V × κ → V × κ → ℝ}
  (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y) (hd : ∀ y, rate J y < d y)
  {f : (V × κ → ℝ) → ℝ} {g : V × κ → (V × κ → ℝ) → ℝ}

include hJ hJ0 hd

theorem coordinate_row (hf : Tame (fun _ => 0) f) (hg : ∀ i, Tame (fun _ => 0) (g i))
    (h : ∀ i ξ, HasDerivAt (fun t => f (update ξ i t))
      (g i ξ + (-1) * (row B i ξ * f ξ)) (ξ i)) (x : V) (k : κ) :
    let E := expect (tensor κ J) (fun p => d p.1)
    let u := fun i => E fun ξ => ξ i * f ξ
    d x * u (x,k) + (∑ l, B x k l * u (x,l)) - ∑ y, J x y * u (y,k) = E (g (x,k)) := by
  intro E u
  have hc := tensor_symm (κ := κ) hJ
  have hn := tensor_nonneg (κ := κ) hJ0
  have ht := tensor_rate (κ := κ) hd
  have hr := (tame_row_mul B hf (x,k)).const_mul (-1)
  have hi := coordinate hc hn (d := fun p => d p.1) ht hf ((hg (x,k)).add hr)
    (x,k) (h _)
  rw [Predict.sum_tensor, expect_add hc hn ht (hg _) hr, expect_const_mul] at hi
  have hr' : E (fun ξ => row B (x,k) ξ * f ξ) = ∑ l, B x k l * u (x,l) := by
    change expect (tensor κ J) (fun p => d p.1) _ = _
    simp only [row, sum_mul, mul_assoc]
    rw [expect_sum hc hn ht _ fun l _ => (hf.coord_mul (x,l)).const_mul (B x k l)]
    simp only [expect_const_mul]
    rfl
  change d x * u (x,k) - ∑ y, J x y * u (y,k) =
    E (g (x,k)) + (-1) * E (fun ξ => row B (x,k) ξ * f ξ) at hi
  rw [hr'] at hi
  linarith

theorem expect_linear_mul
    (hG : ∀ u w : V × κ → ℝ, (∀ x k, d x * u (x,k) + (∑ l, B x k l * u (x,l)) -
      ∑ y, J x y * u (y,k) = w (x,k)) → ∀ x, u x = ∑ y, G x y * w y)
    (hf : Tame (fun _ => 0) f) (hg : ∀ i, Tame (fun _ => 0) (g i))
    (h : ∀ i ξ, HasDerivAt (fun t => f (update ξ i t))
      (g i ξ + (-1) * (row B i ξ * f ξ)) (ξ i)) (c : V × κ → ℝ) :
    expect (tensor κ J) (fun p => d p.1) (fun ξ => linear c ξ * f ξ) =
      ∑ y, ∑ z, c y * G y z * expect (tensor κ J) (fun p => d p.1) (g z) := by
  let E := expect (tensor κ J) (fun p => d p.1)
  have hu := hG (fun i => E fun ξ => ξ i * f ξ) (fun i => E (g i))
    (coordinate_row hJ hJ0 hd hf hg h)
  have he : (fun ξ => linear c ξ * f ξ) = fun ξ => ∑ y, c y * (ξ y * f ξ) := by
    funext ξ
    simp only [linear, sum_mul, mul_assoc]
  rw [he, expect_sum (tensor_symm hJ) (tensor_nonneg hJ0) (tensor_rate hd) _
    fun y _ => (hf.coord_mul y).const_mul _]
  refine sum_congr rfl fun y _ => ?_
  rw [expect_const_mul]
  change c y * E (fun ξ => ξ y * f ξ) = _
  rw [hu, mul_sum]
  exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Gaussian
end
