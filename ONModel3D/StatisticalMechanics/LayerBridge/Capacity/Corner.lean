module

public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Slope
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Rectangle
import Mathlib.Analysis.Calculus.MeanValue

/-! Moving the lower corner from a positive field to the origin
in the two-source estimate of ising-ii/center.md, lines 31–49 and
os/vector/bridge.md, lines 40–44. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity

open LeeYang

variable {I E : Type*} [Fintype I] [Fintype E] {N : ℕ+}
  (u v : E → I) (J : E → ℝ) (j : Fin N) {f g : I → ℝ}
  {A C l M : ℝ} {U : (I → Spin N) → ℝ}

private theorem pressure_first_le (g : I → ℝ) (hf : (∑ i, |f i|) ≤ A)
    (hU : Continuous U) (t s : ℝ) :
    |pressure u v J j f g U t s - pressure u v J j f g U 0 s| ≤ A * |t| := by
  have hmean (z : ℝ) : ‖mean (field u v J j f g z s U) (projection f j)‖ ≤ A := by
    rw [Real.norm_eq_abs]
    exact abs_mean_le (continuous_field u v J j f g z s hU) (continuous_projection f j)
      (fun σ => (abs_projection_le f j σ).trans hf)
  have ht := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z => pressure u v J j f g U z s)
    (f' := fun z => mean (field u v J j f g z s U) (projection f j))
    (fun z _ => (pressure_deriv u v J j f g hU z s).hasDerivWithinAt)
    (fun z _ => hmean z) (Set.mem_univ 0) (Set.mem_univ t)
  simpa only [Real.norm_eq_abs, sub_zero] using ht

theorem pressure_sub_le (hf : (∑ i, |f i|) ≤ A) (hg : (∑ i, |g i|) ≤ A)
    (hU : Continuous U) (t s : ℝ) :
    |pressure u v J j f g U t s - pressure u v J j f g U 0 0| ≤ A * (|t| + |s|) := by
  rw [mul_add]
  refine (abs_sub_le _ (pressure u v J j f g U 0 s) _).trans
    (add_le_add (pressure_first_le u v J j g hf hU t s) ?_)
  have he (r : ℝ) : field u v J j f g 0 r U = field u v J j g f r 0 U := by
    funext σ
    simp only [field, zero_mul, add_zero]
  rw [pressure, pressure, he, he]
  exact pressure_first_le u v J j f hg hU s 0

theorem pressure_rectangle (hf : (∑ i, |f i|) ≤ A) (hg : (∑ i, |g i|) ≤ A)
    (hU : Continuous U)
    (hc : ∀ t s : ℝ, 0 < t → 0 < s →
      t*s*|covariance (field u v J j f g t s U) (projection f j) (projection g j)| ≤ C)
    (hl : 0 < l) (hm : l ≤ M) :
    let P := pressure u v J j f g U
    |P 0 0 + P M M - P l M - P M l| ≤ C * (Real.log M - Real.log l)^2 + A * (l+l) :=
  rectangle_zero (pressure_deriv u v J j f g hU) (projection_deriv u v J j f g hU)
    hc (pressure_sub_le u v J j hf hg hU) hl hm

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity
end
