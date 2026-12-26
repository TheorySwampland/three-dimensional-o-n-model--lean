module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Potential.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Cost
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The perspective of the separable cost over a time interval of length `t`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Potential

open Transport Set

variable {c : ℝ → ℝ} {t s H : ℝ}

/-- The upper curvature bound for the cost is a quadratic tangent bound. -/
theorem cost_tangent (hc : Smooth c) (hb : ∀ x, deriv (deriv c) x ≤ 1) (x y : ℝ) :
    c y ≤ c x + deriv c x * (y - x) + (y - x) ^ 2 / 2 := by
  let F := fun t : ℝ => t * t / 2 - c t
  have hF (t : ℝ) : HasDerivAt F (t - deriv c t) t := by
    have h := (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).div_const 2).sub (hc.hasDerivAt t)
    exact h.congr_deriv (by ring)
  have hM : Monotone (deriv F) := by
    rw [show deriv F = fun t => t - deriv c t from funext fun t => (hF t).deriv]
    exact monotone_of_hasDerivAt_nonneg
      (fun t => (hasDerivAt_id' t).sub (hc.hasDerivAt_deriv t)) (fun t => sub_nonneg.mpr (hb t))
  have hcv := hM.convexOn_univ_of_deriv (fun t => (hF t).differentiableAt)
  rcases lt_trichotomy x y with h | h | h
  · have h1 := hcv.deriv_le_slope (mem_univ _) (mem_univ _) h (hF x).differentiableAt
    rw [slope_def_field, (hF x).deriv, le_div_iff₀ (sub_pos.mpr h)] at h1
    dsimp only [F] at h1
    linarith only [h1]
  · simp [h]
  · have h1 := hcv.slope_le_deriv (mem_univ _) (mem_univ _) h (hF x).differentiableAt
    rw [slope_def_field, (hF x).deriv, div_le_iff₀ (sub_pos.mpr h)] at h1
    dsimp only [F] at h1
    linarith only [h1]

variable {ι : Type*} [Fintype ι]
local notation "E" => (ι → ℝ)

/-- Displacement cost over time `t`. -/
def action (c : ℝ → ℝ) (t : ℝ) (z : E) : ℝ := t * ∑ i, c (z i / t)

/-- Gradient of the displacement cost. -/
def velocity (c : ℝ → ℝ) (t : ℝ) (z : E) : E := fun i => deriv c (z i / t)

/-- The straight path minimizes the cost of splitting the displacement in two. -/
theorem action_split (hc : Smooth c) (hs : s ∈ Ioo 0 1) (x y w : E) :
    cost c (x, y) ≤ action c s (x - w) + action c (1 - s) (w - y) := by
  have hs0 := hs.1
  have hs1 := sub_pos.mpr hs.2
  rw [cost, action, action, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := hc.strictConvexOn.convexOn.2 (mem_univ ((x i - w i) / s))
    (mem_univ ((w i - y i) / (1 - s))) hs0.le hs1.le (by ring)
  simp only [smul_eq_mul, mul_div_cancel₀ _ hs0.ne', mul_div_cancel₀ _ hs1.ne',
    sub_add_sub_cancel] at h
  exact h

theorem action_tangent (hc : Smooth c) (hb : ∀ x, deriv (deriv c) x ≤ 1) (ht : 0 < t)
    (z v : E) : action c t (z + v) ≤ action c t z +
      dotProduct (velocity c t z) v + t⁻¹ / 2 * dotProduct v v := by
  simp only [action, velocity, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (mul_le_mul_of_nonneg_left (cost_tangent hc hb (z i / t) ((z + v) i / t)) ht.le).trans_eq ?_
  rw [Pi.add_apply]
  field_simp
  ring

theorem action_increment (hc : Smooth c) (hp : ∀ x, |deriv c x| ≤ H) (ht : 0 < t)
    (z v : E) : action c t (z + v) ≤ action c t z + H * ∑ i, |v i| := by
  simp only [action, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := c) (C := H)
    (fun x _ => (hc.hasDerivAt x).differentiableAt) (fun x _ => by simpa using hp x)
    (mem_univ (z i / t)) (mem_univ ((z + v) i / t))
  simp only [Real.norm_eq_abs, Pi.add_apply, add_div, add_sub_cancel_left, abs_div,
    abs_of_pos ht] at h
  have h1 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) ht.le
  rw [mul_sub, mul_left_comm t H, mul_div_cancel₀ _ ht.ne'] at h1
  rw [Pi.add_apply, add_div]
  linarith only [h1]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Potential
end
