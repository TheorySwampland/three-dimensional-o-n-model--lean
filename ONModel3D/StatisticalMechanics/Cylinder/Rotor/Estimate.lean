module

public import ONModel3D.StatisticalMechanics.Cylinder.Rotor.Evolution
public import ONModel3D.StatisticalMechanics.Cylinder.Rotor.Independence
public import ONModel3D.StatisticalMechanics.Cylinder.Definition
import Mathlib.Tactic.Ring

/-! The one-dimensional mean-value estimate for the compensated
operator product, restricted to a vector of bounded stabilizer cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Rotor

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology InnerProductSpace

variable {N d L : ℕ+} {R : Action N d} {r : ℕ} {ρ c C B ε : ℝ}

open scoped NNReal

variable {v : ℝ≥0} {K t : ℝ}

variable {hR : IsType R} {x : Carrier d}

def budget (N L : ℕ+) (v : ℝ≥0) (K C : ℝ) :=
  defect L v K (order N).length + (v:ℝ) * (C/L.val)

theorem curve_bound (hK : Bounded hR L K) (hv : v ≠ 0) (hc : HasCasimir R c)
    (hC : 0 ≤ C) (hx : Stable hR C x) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    DifferentiableAt ℝ (curve R L v c x) t ∧
      ‖deriv (curve R L v c x) t‖ ≤ budget N L v K C * ‖x‖ := by
  obtain ⟨D, hd, he⟩ := differential hK hv (order_nodup N) ht
  have hh := curve_deriv hd c x
  refine ⟨hh.differentiableAt, ?_⟩
  rw [hh.deriv, norm_smul, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg _ _ _ _)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (weight_le L v (Casimir.nonneg hR hc) ht)).trans ?_
  refine (error_le (mul_nonneg v.coe_nonneg ht.1) (product_norm hR L v (order N) t)
    he (stable_error hc L hx)).trans ?_
  exact mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right v.coe_nonneg ht.2) (by positivity))) (norm_nonneg _)

theorem comparison (hK : Bounded hR L K) (hv : v ≠ 0) (hc : HasCasimir R c)
    (hC : 0 ≤ C) (hx : Stable hR C x) :
    ‖product R L v (order N) 1 x - weight L v c 0 • x‖ ≤ budget N L v K C * ‖x‖ := by
  have hh (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) := curve_bound hK hv hc hC hx hs
  have hm := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun s hs => (hh s hs).1) (fun s hs => (hh s hs).2)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have hw : weight L v c 1 = 1 := by simp [weight]
  simpa only [curve, hw, one_smul, product_zero, one_apply_eq_self, sub_zero, norm_one,
    mul_one] using hm

theorem weight_zero (hρ : 0 < ρ) (r : ℕ) (L : ℕ+) (c : ℝ) :
    weight L ((r:ℝ)/ρ).toNNReal c 0 = Real.exp (-(r:ℝ) * shift ρ c L) := by
  rw [weight, Real.coe_toNNReal _ (by positivity), shift]
  congr 1
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem estimate (hK : Bounded hR L K) (hr : 0 < r) (hρ : 0 < ρ) (hc : HasCasimir R c)
    (hC : 0 ≤ C) (hx : Stable hR C x) :
    ‖(∫ a, R (turn L a) x ∂law N r ρ) - Real.exp (-(r:ℝ) * shift ρ c L) • x‖ ≤
      budget N L ((r:ℝ)/ρ).toNNReal K C * ‖x‖ := by
  rw [integral_turn hR, ← weight_zero hρ]
  exact comparison hK (Real.toNNReal_pos.mpr (by positivity)).ne' hc hC hx

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Rotor
end
