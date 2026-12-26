module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito.Segment
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Divergence.Derivative
import Mathlib.Tactic

/-! Taylor's formula in space with quantitative errors from the moduli of the
first or second spatial derivatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito

open Mesh Elliptic Set

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ε K : ℝ}

def quad (A : ι → ι → ℝ) (y : State ι) : ℝ := ∑ i, (∑ j, A i j * y j) * y i

omit [DecidableEq ι] in
theorem norm_segment (y : State ι) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ‖t • y‖ ≤ ‖y‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

theorem first_order {f : State ι → ℝ} (hf : ContDiff ℝ 1 f) (x y : State ι)
    (hK : 0 ≤ K) (h : ∀ z i, |D i f z - D i f x| ≤ ε + K * ‖z - x‖) :
    |f (x + y) - f x - ∑ i, D i f x * y i| ≤
      (Fintype.card ι : ℝ) * ((ε + K * ‖y‖) * ‖y‖) := by
  have he (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (i : ι) :
      |D i f (x + t • y) - D i f x - t * (0:ℝ)| ≤ ε + K * ‖y‖ := by
    rw [mul_zero, sub_zero]
    refine (h (x + t • y) i).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hK))
    rw [add_sub_cancel_left]
    exact norm_segment y ht
  have hi := segment (fun t => f (x + t • y)) (fun t i => D i f (x + t • y))
    (fun i => D i f x) (fun _ => 0) y
    (fun t _ => line_derivative (hf.differentiable one_ne_zero) x y t) he
  simpa only [one_smul, zero_smul, add_zero, zero_mul, Finset.sum_const_zero, zero_div, sub_zero]
    using hi

theorem second_order {f : State ι → ℝ} (hf : ContDiff ℝ 2 f) (x y : State ι)
    (he : 0 < ε) (hK : 0 ≤ K)
    (h : ∀ z i j, |D j (D i f) z - D j (D i f) x| ≤ ε + K * ‖z - x‖) :
    |f (x + y) - f x - (∑ i, D i f x * y i) - quad (fun i j => D j (D i f) x) y / 2| ≤
      (Fintype.card ι : ℝ) ^ 2 * ((ε + K * ‖y‖) * ‖y‖ ^ 2) := by
  let p (i : ι) := D i f x
  let q (i : ι) := ∑ j, D j (D i f) x * y j
  have h₁ (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (i : ι) :
      |D i f (x + t • y) - p i - t * q i| ≤
        (Fintype.card ι : ℝ) * ((ε + K * ‖y‖) * ‖y‖) := by
    have hh := first_order (Divergence.D_c1 hf i) x (t • y) hK (fun z j => h z i j)
    have hq : t * q i = ∑ j, D j (D i f) x * (t • y) j := by
      simp only [q, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_left_comm t]
    rw [hq]
    refine hh.trans ?_
    have hty := norm_segment y ht
    gcongr
  have h₂ := segment (fun t => f (x + t • y)) (fun t i => D i f (x + t • y)) p q y
    (fun t _ => line_derivative (hf.differentiable (by norm_num)) x y t) h₁
  simp only [one_smul, zero_smul, add_zero] at h₂
  refine h₂.trans_eq ?_
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito
end
