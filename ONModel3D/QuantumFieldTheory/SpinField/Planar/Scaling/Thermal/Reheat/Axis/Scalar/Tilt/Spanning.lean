module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Tilt.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The time normals of admissible tilted charts determine all three
components of a vector at a displacement with both transverse coordinates. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Critical Matrix QFTInfra.Foundation
open NonGaussian.Harmonic.Pair (axisPoint)

theorem tilt_spanning (r : ℝ) (hr : 0 < r) (y v : Point 2)
    (hy : ∀ j : Fin 3, j ≠ 0 → y j ≠ 0)
    (h : ∀ O : Matrix (Fin 3) (Fin 3) ℝ, O.transpose * O = 1 → ∀ t > (0:ℝ),
      Rotation.Positive 0 (fun i : Fin 2 => O.mulVec (![0,axisPoint r] i - y) + axisPoint (-t)) →
      O.mulVec v 0 = 0) : v = 0 := by
  have hread (j : Fin 3) (hj : j ≠ 0) (a : ℝ) (ha : y 0 + a*y j < 0) :
      v 0 + a*v j = 0 := by
    obtain ⟨O,hO,t,ht,hp,c,hc,hrow⟩ := tilt_slope r hr y j hj a ha
    have hvalue : O.mulVec v 0 = c * (v 0+a*v j) := by
      rw [Matrix.mulVec_apply_eq_sum]
      simp_rw [hrow, mul_assoc]
      rw [← Finset.mul_sum]
      congr 1
      simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact (mul_eq_zero.mp (hvalue.symm.trans (h O hO t ht hp))).resolve_left hc.ne'
  have hcoord (j : Fin 3) (hj : j ≠ 0) : v 0 = 0 ∧ v j = 0 := by
    let a := (-1-y 0) / y j
    let b := (-2-y 0) / y j
    have ha : y 0 + a*y j = -1 := by
      dsimp only [a]
      rw [div_mul_cancel₀ _ (hy j hj)]
      ring
    have hb : y 0 + b*y j = -2 := by
      dsimp only [b]
      rw [div_mul_cancel₀ _ (hy j hj)]
      ring
    have h₁ := hread j hj a (by rw [ha]; exact neg_lt_zero.mpr one_pos)
    have h₂ := hread j hj b (by rw [hb]; exact neg_lt_zero.mpr zero_lt_two)
    have hab : a-b ≠ 0 := by
      dsimp only [a,b]
      rw [← sub_div, show (-1-y 0)-(-2-y 0) = 1 by ring]
      exact div_ne_zero one_ne_zero (hy j hj)
    have hz : (a-b)*v j = 0 := by
      rw [sub_mul]
      linarith only [h₁,h₂]
    have hv := (mul_eq_zero.mp hz).resolve_left hab
    exact ⟨by simpa only [hv,mul_zero,add_zero] using h₁,hv⟩
  funext j
  change v j = 0
  by_cases hj : j = 0
  · subst j
    exact (hcoord 1 (by decide)).1
  exact (hcoord j hj).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
