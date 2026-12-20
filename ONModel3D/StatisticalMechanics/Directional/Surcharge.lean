module

public import ONModel3D.StatisticalMechanics.Directional.Fiber
import Mathlib.Tactic.Linarith

/-! Replacing two representative heights by the sampled heights,
ising-ii/random.md, lines 75–91. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open scoped InnerProductSpace

theorem surcharge {N : ℕ+} {β δ : ℝ} {e f s t x y : Spin N} (hb : 0 ≤ β)
    (hx : ‖foot e x - foot e s‖ ≤ δ) (hy : ‖foot f y - foot f t‖ ≤ δ) :
    β * (height e s * height f t * |⟪e.val, f.val⟫_ℝ| + 8 * Real.sqrt δ) ≤
      β * height e x * height f y * |⟪e.val, f.val⟫_ℝ| + 12 * β * Real.sqrt δ := by
  have hd := (norm_nonneg _).trans hx
  have hs : Real.sqrt (2*δ) ≤ 2 * Real.sqrt δ := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow, Real.sq_sqrt hd]
    exact ⟨mul_nonneg zero_le_two (Real.sqrt_nonneg δ), by linarith⟩
  have step {a b u : Spin N} (h : ‖foot a b - foot a u‖ ≤ δ) (v z : Spin N) :
      (height a u - height a b) * height v z ≤ 2 * Real.sqrt δ := by
    have hl := le_of_abs_le (height_sub_le ((norm_sub_rev _ _).trans_le h))
    exact (mul_le_mul_of_nonneg_right hl (height_nonneg v z)).trans
      ((mul_le_of_le_one_right (Real.sqrt_nonneg _) (height_le v z)).trans hs)
  have h₃ : height e s * height f t - height e x * height f y ≤ 4 * Real.sqrt δ := by
    linarith only [step hx f t, step hy e x]
  have h₄ := (mul_le_mul_of_nonneg_right h₃ (height_nonneg e f)).trans
    (mul_le_of_le_one_right (by positivity) (height_le e f))
  unfold height at h₄ ⊢
  linarith only [mul_le_mul_of_nonneg_left h₄ hb]

end QFTModel.ONModel3D.StatisticalMechanics.Directional
