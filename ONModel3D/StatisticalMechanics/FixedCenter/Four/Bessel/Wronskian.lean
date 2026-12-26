module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Bessel.Derivative
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Ring

/-! The Wronskian with respect to logarithmic strength is the product
of the two coefficients times the difference in their conditional means.
Its derivative has no first-moment terms, so one calculation controls
both the sign and the Lipschitz constant of the difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Bessel

variable {d : ℝ} {i j : ℕ}

def product (i j : ℕ) (d : ℝ) : ℝ := I d i * I d j

def wronskian (i j : ℕ) (d : ℝ) : ℝ := H d i * I d j - I d i * H d j

theorem product_pos (hd : 0 < d) (i j : ℕ) : 0 < product i j d :=
  mul_pos (I_pos hd i) (I_pos hd j)

theorem wronskian_eq (hd : 0 < d) (i j : ℕ) :
    wronskian i j d = (psi d i - psi d j) * product i j d := by
  rw [wronskian, product, H_eq hd, H_eq hd]
  ring

@[simp] theorem wronskian_zero (i j : ℕ) : wronskian i j 0 = 0 := by
  simp [wronskian]

theorem continuous_product (i j : ℕ) : Continuous (product i j) :=
  (continuous_I i).mul (continuous_I j)

theorem continuous_wronskian (i j : ℕ) : Continuous (wronskian i j) :=
  ((continuous_H i).mul (continuous_I j)).sub ((continuous_I i).mul (continuous_H j))

theorem hasDerivAt_product (hd : 0 < d) (i j : ℕ) :
    HasDerivAt (product i j) ((psi d i + psi d j) * product i j d / d) d := by
  refine ((hasDerivAt_I hd i).fun_mul (hasDerivAt_I hd j)).congr_deriv ?_
  rw [H_eq hd, H_eq hd, product]
  ring

theorem hasDerivAt_wronskian (hd : 0 < d) (i j : ℕ) :
    HasDerivAt (wronskian i j) (((i : ℝ) ^ 2 - (j : ℝ) ^ 2) * product i j d / d) d := by
  refine (((hasDerivAt_H hd i).fun_mul (hasDerivAt_I hd j)).fun_sub
    ((hasDerivAt_I hd i).fun_mul (hasDerivAt_H hd j))).congr_deriv ?_
  rw [product]
  ring

theorem from_origin {F : ℝ → ℝ} (hc : Continuous F) (h0 : 0 ≤ F 0)
    (hs : ∀ x : ℝ, 0 < x → ∃ r : ℝ, HasDerivAt F r x ∧ 0 ≤ r) (hd : 0 < d) : 0 ≤ F d := by
  have hm : MonotoneOn F (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) hc.continuousOn
    · rw [interior_Ici]
      intro x hx
      obtain ⟨_, h, _⟩ := hs x hx
      exact h.differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro x hx
      obtain ⟨_, h, hr⟩ := hs x hx
      rwa [h.deriv]
  exact h0.trans (hm le_rfl hd.le hd.le)

theorem wronskian_nonneg (hd : 0 < d) (hij : j ≤ i) : 0 ≤ wronskian i j d := by
  refine from_origin (continuous_wronskian i j) (by simp) (fun x hx => ?_) hd
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg j) (Nat.cast_le (α := ℝ) |>.mpr hij) 2
  exact ⟨_, hasDerivAt_wronskian hx i j,
    div_nonneg (mul_nonneg (sub_nonneg.mpr hsq) (product_pos hx _ _).le) hx.le⟩

theorem wronskian_le (hd : 0 < d) (hij : j ≤ i) :
    wronskian i j d ≤ ((i : ℝ) - j) * product i j d := by
  have h : (j : ℝ) ≤ i := Nat.cast_le.mpr hij
  apply sub_nonneg.mp
  refine from_origin (F := fun x => ((i : ℝ) - j) * product i j x - wronskian i j x)
    ((continuous_const.mul (continuous_product _ _)).sub (continuous_wronskian _ _))
    ?_ (fun x hx => ?_) hd
  · rw [wronskian_zero, sub_zero]
    exact mul_nonneg (sub_nonneg.mpr h)
      (mul_nonneg (I_nonneg le_rfl _) (I_nonneg le_rfl _))
  · refine ⟨_, ((hasDerivAt_product hx i j).const_mul _).fun_sub
      (hasDerivAt_wronskian hx i j), ?_⟩
    rw [← mul_div_assoc, ← sub_div, ← mul_assoc, ← sub_mul]
    refine div_nonneg (mul_nonneg ?_ (product_pos hx _ _).le) hx.le
    rw [sq_sub_sq, mul_comm ((i : ℝ) + j)]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (add_le_add (psi_ge hx i) (psi_ge hx j))
      (sub_nonneg.mpr h))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Bessel
end
