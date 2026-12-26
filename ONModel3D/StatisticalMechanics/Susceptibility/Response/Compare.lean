module

public import ONModel3D.StatisticalMechanics.Susceptibility.Response.Shift

/-! Transfer the angular response to the background using the squared difference of square roots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Response

open Finset Filter
open PhaseDiagram.Threshold (Side Cube project)
open PhaseDiagram.Decay.Radial (rad)
open Stiffness.Slab (torusKernel fieldKernel)
open Window (level radius gradient)
open Torus (frame)
open scoped Topology

variable {N : ℕ+} {i j k l : Fin N} {D β h ε w v s B C : ℝ} {L : Side} {n a : ℕ}

variable {b φ : ZMod L.val → ℝ} {T K : Cube L → Cube L → ℝ}

def cost (b : ZMod L.val → ℝ) (T K : Cube L → Cube L → ℝ) (x y : Cube L) : ℝ :=
  b (x 0) * b (y 0) * (Real.sqrt (T x y) - Real.sqrt (K x y))^2

theorem root_pair {t k : ℝ} (ht : 0 ≤ t) (hk : 0 ≤ k) :
    t ≤ 2*k + 2*(Real.sqrt t - Real.sqrt k)^2 ∧
    k ≤ 2*t + 2*(Real.sqrt t - Real.sqrt k)^2 := by
  constructor
  · nlinarith only [Real.sq_sqrt ht,Real.sq_sqrt hk,sq_nonneg (Real.sqrt t - 2*Real.sqrt k)]
  nlinarith only [Real.sq_sqrt ht,Real.sq_sqrt hk,sq_nonneg (Real.sqrt k - 2*Real.sqrt t)]

theorem form_compare (hb : ∀ z, 0 ≤ b z) (ht : ∀ x y, 0 ≤ T x y) (hk : ∀ x y, 0 ≤ K x y)
    (hφ : ∀ z, 0 ≤ φ z ∧ φ z ≤ w) :
    form b φ K ≤ 2 * form b φ T + 2 * w^2 * ∑ x, ∑ y, cost b T K x y := by
  simp only [form,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  have hb' := mul_nonneg (hb (x 0)) (hb (y 0))
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (root_pair (ht x y) (hk x y)).2 hb')
    (sq_nonneg (φ (x 0) - φ (y 0)))
  have hm : (φ (x 0) - φ (y 0))^2 ≤ w^2 :=
    sq_le_sq.mpr ((abs_le.mpr ⟨by linarith [(hφ (x 0)).1,(hφ (y 0)).2],
      by linarith [(hφ (y 0)).1,(hφ (x 0)).2]⟩).trans (le_abs_self _))
  have hc := mul_le_mul_of_nonneg_right hm
    (mul_nonneg hb' (sq_nonneg (Real.sqrt (T x y) - Real.sqrt (K x y))))
  unfold cost
  linarith only [h,hc]

theorem near_compare (hε : 0 < ε) (hb : ∀ z, ε ≤ b z) (ht : ∀ x y, 0 ≤ T x y)
    (hk : ∀ x y, 0 ≤ K x y) (n : ℕ) :
    near n T ≤ 2 * near n K + (2 / ε^2) * ∑ x, ∑ y, cost b T K x y := by
  simp only [near,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  have h := mul_le_mul_of_nonneg_left (root_pair (ht x y) (hk x y)).1
    (Scale.weight_nonneg n (Kernel.lift (y-x)))
  have hl : Scale.weight n (Kernel.lift (y-x)) ≤ b (x 0) * b (y 0) / ε^2 := (Scale.weight_le_one n (Kernel.lift (y-x))).trans
    ((one_le_div (by positivity : 0 < ε^2)).mpr (by
      rw [sq]
      exact mul_le_mul (hb (x 0)) (hb (y 0)) hε.le (hε.le.trans (hb _))))
  have hh := mul_le_mul_of_nonneg_right hl
    (sq_nonneg (Real.sqrt (T x y) - Real.sqrt (K x y)))
  rw [div_eq_mul_inv] at hh
  rw [div_eq_mul_inv,cost]
  linarith only [h,hh]

theorem far_compare {R : Cube L → Cube L → ℝ} (hr : ∀ x y, 0 ≤ R x y)
    (hu : ∀ x y, T x y ^ 2 ≤ C * K x y ^ 2 + R x y) (n : ℕ) :
    far n T ≤ C * far n K + ∑ x, ∑ y, R x y := by
  simp only [far,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  split
  · exact hu x y
  rw [mul_zero,zero_add]
  exact hr x y

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Response
end
