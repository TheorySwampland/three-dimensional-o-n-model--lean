module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Monotone
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Geometric convexity and an order-five bound at small radii
control the loss between arbitrary positive radii. The initial
constant disappears by monotonicity of the weighted profile. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width

open Filter Set Stress.Shear
open scoped Topology

theorem fifth_growth {g : ℝ → ℝ} {B a b d : ℝ}
    (hg : ∀ t > (0:ℝ), 0 ≤ g t)
    (hc : ∀ x > (0:ℝ), ∀ y > (0:ℝ), ∀ z > (0:ℝ),
      z^2 = x*y → g z ^ 2 ≤ g x * g y)
    (hB : ∀ s ∈ Ioc (0:ℝ) 1, s^5 * g s ≤ B)
    (ha : 0 < a) (hab : a ≤ b) (hd : b ≤ d*a) :
    g a ≤ d^5 * g b := by
  have hb := ha.trans_le hab
  let c := b + 1
  have hbc : b < c := lt_add_one _
  have h₀ := hb.trans hbc
  let F (r : ℝ) := (c*r)^5 * g (c*r)
  have hf (r : ℝ) (hr : 0 < r) : 0 ≤ F r :=
    mul_nonneg (pow_pos (mul_pos h₀ hr) 5).le (hg _ (mul_pos h₀ hr))
  have hv : GeometricConvex F := by
    intro x hx _ y hy _ z hz hzy
    have he : (c*z)^2 = c*x*(c*y) := by rw [mul_pow,hzy]; ring
    have hp : ((c*z)^5)^2 = (c*x)^5 * (c*y)^5 := by
      rw [← pow_mul,Nat.mul_comm, pow_mul,he,mul_pow]
    unfold F
    rw [mul_pow,hp,mul_mul_mul_comm ((c*x)^5) (g (c*x))]
    exact mul_le_mul_of_nonneg_left (hc _ (mul_pos h₀ hx) _ (mul_pos h₀ hy) _
      (mul_pos h₀ hz) he) (by positivity)
  have hs : Subpower F := by
    apply Subpower.of_bound (C := B)
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (one_div_pos.mpr h₀))]
      with r hr hr'
    have hr₀ : 0 < r := hr
    rw [Real.norm_of_nonneg (hf r hr₀)]
    exact hB _ ⟨mul_pos h₀ hr₀,by rw [mul_comm]; exact ((lt_div_iff₀ h₀).mp hr').le⟩
  have hm := (hv.monotone (fun r hr _ => hf r hr) hs)
    (show a/c ∈ Ioo (0:ℝ) 1 from ⟨div_pos ha h₀,(div_lt_one h₀).mpr (hab.trans_lt hbc)⟩)
    (show b/c ∈ Ioo (0:ℝ) 1 from ⟨div_pos hb h₀,(div_lt_one h₀).mpr hbc⟩)
    (div_le_div_of_nonneg_right hab h₀.le)
  simp only [F,mul_div_cancel₀ _ h₀.ne'] at hm
  refine le_of_mul_le_mul_left (hm.trans ?_) (pow_pos ha 5)
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le hd 5) (hg _ hb)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width
