module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Gaussian.Derivative

/-! Integration by parts for the unchanged coupling, keeping the equation for
one coordinate before applying an inverse. This is the scalar step of
FixedCenter.Large.Wick.expect_linear_mul. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Gaussian

open Stiffness Large.Wick Finset Function

theorem coordinate {W : Type*} [Fintype W] [DecidableEq W] {J : W → W → ℝ} {d : W → ℝ}
    (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y) (hd : ∀ y, rate J y < d y)
    {f g : (W → ℝ) → ℝ} (hf : Tame (fun _ => 0) f) (hg : Tame (fun _ => 0) g)
    (i : W) (h : ∀ ξ, HasDerivAt (fun t => f (update ξ i t)) (g ξ) (ξ i)) :
    d i * expect J d (fun ξ => ξ i * f ξ) -
      ∑ y, J i y * expect J d (fun ξ => ξ y * f ξ) = expect J d g := by
  have h₁ := average_leg hJ hf.1 hg.1 i h
  have hs : Tame (fun _ => 0) fun ξ => f ξ * ∑ y, J i y * ξ y := by
    simpa only [linear, mul_comm] using tame_linear_mul (fun _ => le_rfl) hf (J i)
  have h₂ := moment_sweep (rate_nonneg hJ0) (tame_average hJ hJ0 (hg.add hs)) hd
    (x := (id : W → W)) ∅ i
  rw [← h₁, sum_empty, mul_zero, add_zero] at h₂
  change d i * expect J d _ = expect J d _ at h₂
  rw [h₂, expect_add hJ hJ0 hd hg hs]
  have he : (fun ξ : W → ℝ => f ξ * ∑ y, J i y * ξ y) =
      fun ξ => ∑ y, J i y * (ξ y * f ξ) := by
    funext ξ
    rw [mul_sum]
    exact sum_congr rfl fun y _ => by ring
  rw [he, expect_sum hJ hJ0 hd _ fun y _ => (hf.coord_mul y).const_mul _]
  simp only [expect_const_mul, add_sub_cancel_right]

variable {V κ : Type*} [DecidableEq κ] {J : V → V → ℝ} {d : V → ℝ}

theorem tensor_symm (hJ : ∀ x y, J x y = J y x) (p q : V × κ) :
    Predict.tensor κ J p q = Predict.tensor κ J q p := by
  simp only [Predict.tensor, hJ p.1, eq_comm (a := p.2)]

theorem tensor_nonneg (hJ0 : ∀ x y, 0 ≤ J x y) (p q : V × κ) :
    0 ≤ Predict.tensor κ J p q := by
  unfold Predict.tensor
  split
  exacts [hJ0 _ _, le_rfl]

variable [Fintype V] [Fintype κ]

theorem tensor_rate (hd : ∀ y, rate J y < d y) (p : V × κ) :
    rate (Predict.tensor κ J) p < d p.1 := by
  rw [Predict.rate_tensor]
  exact hd _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Gaussian
end
