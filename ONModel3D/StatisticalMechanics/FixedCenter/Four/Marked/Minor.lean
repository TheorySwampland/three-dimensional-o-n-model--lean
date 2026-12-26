module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Marked.Exterior

/-! In the signed inequality take a two-site test orthogonal to the
magnetization. Dropping one nonnegative diagonal term gives the needed
minor comparison without dividing by a possibly vanishing magnetization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Marked

open LeeYang Moderate.Compare Column
open Large.Plane (energy)
open LayerBridge.Capacity (mean_sub)

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b : Fin N} {hab : a ≠ b}
  {J : E → ℝ} {g : I → ℝ} {U : (I → Spin N) → ℝ}

omit [Fintype I] in
theorem same_symm (L : ((I → Spin N) → ℝ) → ℝ) (a b : Fin N) (i j : I) :
    same L a b i j = same L a b j i :=
  congrArg L (funext fun _ => congrArg₂ (· - ·) (mul_comm _ _) (mul_comm _ _))

theorem same_sum_le (h : Easy hab J g U) (u v : E → I) (f : I → ℝ) :
    let L := mean (energy a u v J g U)
    ∑ i, ∑ j, f i * f j * same L a b i j ≤ (∑ i, f i * mag L a i)^2 := by
  let H := energy a u v J g U
  have hH : Continuous H := h.continuous_energy u v
  have he (i j : I) : same (mean H) a b i j = pair (mean H) a i j - pair (mean H) b i j :=
    mean_sub H ((continuous_coord i a).mul (continuous_coord j a))
      ((continuous_coord i b).mul (continuous_coord j b)) hH
  have hs := square_sub_le h u v f
  dsimp only at hs
  rw [mean_sub _ (F := fun σ => (projection f a σ)^2) (G := fun σ => (projection f b σ)^2)
    ((continuous_projection f a).pow 2) ((continuous_projection f b).pow 2) hH,
    mean_projection hH] at hs
  change spread (mean H) a f - spread (mean H) b f ≤ _ at hs
  rw [mean_spread hH, mean_spread hH] at hs
  change ∑ i, ∑ j, f i * f j * same (mean H) a b i j ≤ _
  simpa only [he, mul_sub, Finset.sum_sub_distrib] using hs

theorem same_upper (h : Easy hab J g U) (u v : E → I) (i : I) :
    let L := mean (energy a u v J g U)
    same L a b i i ≤ (mag L a i)^2 := by
  classical
  simpa [Pi.single_apply, ite_mul] using same_sum_le h u v (Pi.single i 1)

theorem same_minor (h : Easy hab J g U) (u v : E → I) (i j : I) :
    let L := mean (energy a u v J g U)
    same L a b i i * mag L a j ≤ 2 * mag L a i * same L a b i j := by
  classical
  let L := mean (energy a u v J g U)
  let x := mag L a
  let B := same L a b
  change B i i * x j ≤ 2 * x i * B i j
  have hx (k) : 0 ≤ x k := first_nonneg h u v k
  have hb (k l) : 0 ≤ B k l := split_mean_nonneg h u v k l
  rcases (hx j).eq_or_lt with hj | hj
  · rw [← hj, mul_zero]
    exact mul_nonneg (mul_nonneg zero_le_two (hx i)) (hb i j)
  let f : I → ℝ := x j • Pi.single i 1 - x i • Pi.single j 1
  have hf (z : I → ℝ) : ∑ k, f k * z k = x j * z i - x i * z j := by
    simp [f, Pi.single_apply, sub_mul, Finset.sum_sub_distrib, ite_mul]
  have hg : ∑ k, ∑ l, f k * f l * B k l =
      x j * (x j * B i i - x i * B i j) - x i * (x j * B j i - x i * B j j) := by
    simp only [mul_assoc, ← Finset.mul_sum, hf]
  have hs : ∑ k, ∑ l, f k * f l * B k l ≤ (∑ k, f k * x k)^2 := same_sum_le h u v f
  rw [hg, hf x, show B j i = B i j from same_symm L a b j i] at hs
  apply le_of_mul_le_mul_left _ hj
  linarith only [hs, mul_nonneg (sq_nonneg (x i)) (hb j j)]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Marked
end
