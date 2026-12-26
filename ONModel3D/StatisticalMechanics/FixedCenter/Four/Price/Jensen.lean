module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Noise.Definition
import Mathlib.Tactic

/-! The homogeneous quadratic-over-linear functional used for both one and two
forced endpoints. It vanishes at the corner even when the denominator is zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Price

open Filter
open scoped Topology

variable {t b y z w : ℝ}

def J (t b y : ℝ) := y^2 / (b+t*y)

theorem J_nonneg (ht : 0 < t) (hb : 0 ≤ b) (hy : 0 ≤ y) : 0 ≤ J t b y := by
  unfold J
  positivity

theorem mul_J_le (ht : 0 < t) (hb : 0 ≤ b) (hy : 0 ≤ y) : t * J t b y ≤ y := by
  rcases hy.eq_or_lt with rfl | hy
  · simp [J]
  rw [J, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith only [mul_nonneg hy.le hb]

theorem mul_J_le_sq (ht : 0 < t) (hb : 0 ≤ b) (hy : 0 ≤ y) : b * J t b y ≤ y^2 := by
  rcases hy.eq_or_lt with rfl | hy
  · simp [J]
  rw [J, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith only [show 0 ≤ y^2*(t*y) by positivity]

theorem J_le (ht : 0 < t) (hb : 0 ≤ b) (hy : 0 ≤ y) : J t b y ≤ y/t := by
  rw [le_div_iff₀ ht, mul_comm]
  exact mul_J_le ht hb hy

theorem continuous_J {X : Type*} [TopologicalSpace X] {b y : X → ℝ}
    (ht : 0 < t) (hb : Continuous b) (hy : Continuous y) (hb' : ∀ σ, 0 ≤ b σ)
    (hy' : ∀ σ, 0 ≤ y σ) : Continuous (fun σ => J t (b σ) (y σ)) := by
  rw [continuous_iff_continuousAt]
  intro σ
  rcases (hy' σ).eq_or_lt with hz | hz
  · change Tendsto _ _ (𝓝 (J t (b σ) (y σ)))
    have he : J t (b σ) (y σ) = 0 := by simp [J, ← hz]
    rw [he]
    have hl : Tendsto (fun τ => y τ/t) (𝓝 σ) (𝓝 0) := by
      simpa only [← hz, zero_div] using (hy.tendsto σ).div_const t
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun τ => J_nonneg ht (hb' τ) (hy' τ)) (fun τ => J_le ht (hb' τ) (hy' τ))
  have := hb' σ
  exact (hy.continuousAt.pow 2).div (hb.continuousAt.add
    (continuousAt_const.mul hy.continuousAt)) (show b σ + t*y σ ≠ 0 by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Price
end
