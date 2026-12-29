module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Pairing.Wing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Bootstrap.Future
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Three consecutive advances multiply the test scale by 27/8. The
resulting square-root gain dominates two steps of the future envelope. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Pairing.Wing

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Real Loop.Reverse.Bootstrap

variable {S : Finset Sweep.Site → ℝ} {b R e T H A C : ℝ}

variable {f : ℝ → ℝ}

def cost (f : ℝ → ℝ) (e A : ℝ) := √(e/A) * (1 + future f A)

theorem positive (hf : FiniteWeight f) (hL : ∀ r > (0:ℝ), 0 ≤ f r)
    (ha : 0 < A) (e : ℝ) : 0 ≤ cost f e A :=
  mul_nonneg (sqrt_nonneg _) (add_nonneg zero_le_one ((hL A ha).trans (hf.le ha)))

theorem initial (hf : FiniteWeight f) (hm : MonotoneOn f (Ioi 0))
    (hL : ∀ r > (0:ℝ), 0 ≤ f r) (hr : 0 < R) (hp : 0 < e) :
    cost f e (R/10) ≤ 4 * cost f e R := by
  have hh : √(e/(R/10)) ≤ 4 * √(e/R) := by
    have ht : e/(R/10) = 10 * (e/R) := by ring
    rw [ht,sqrt_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_right (by
      nlinarith only [sq_sqrt (by norm_num : (0:ℝ) ≤ 10)]) (sqrt_nonneg _)
  rw [cost,cost,← mul_assoc]
  exact mul_le_mul hh (add_le_add le_rfl (hf.mono hm (show 0 < R/10 by positivity) hr (by linarith only [hr])))
    (add_nonneg zero_le_one ((hL _ (by positivity)).trans (hf.le (by positivity)))) (by positivity)

theorem growth (hf : FiniteWeight f) (hm : MonotoneOn f (Ioi 0))
    (hL : ∀ r > (0:ℝ), 0 ≤ f r) (ha : 0 < A) (hp : 0 < e) :
    cost f e (3/2*A) ≤ 5/4 * cost f e A := by
  have h₁ := (hf.mono hm (show 0 < 3/2*A by positivity)
    (show 0 < 2*A by positivity) (by linarith only [ha])).trans (hf.step ha)
  have h₂ := sqrt_le_sqrt (div_le_div_of_nonneg_left hp.le ha
    (by linarith only [ha] : A ≤ 3/2*A))
  rw [cost,cost,mul_left_comm (5/4:ℝ)]
  have h₃ : 1 + future f (3/2*A) ≤ 5/4 * (1 + future f A) := by linarith only [h₁]
  exact mul_le_mul h₂ h₃ (add_nonneg zero_le_one ((hL _ (by positivity)).trans
    (hf.le (by positivity)))) (sqrt_nonneg _)

theorem decay (hf : FiniteWeight f) (hm : MonotoneOn f (Ioi 0))
    (hL : ∀ r > (0:ℝ), 0 ≤ f r) (ha : 0 < A) (hp : 0 < e) :
    cost f e (27/8*A) ≤ 7/8 * cost f e A := by
  have hv : 0 ≤ 1 + future f A := add_nonneg zero_le_one ((hL A ha).trans (hf.le ha))
  have hu : 1 + future f (27/8*A) ≤ 25/16 * (1 + future f A) := by
    have h₁ := hf.mono hm (show 0 < 27/8*A by positivity)
      (show 0 < 2*(2*A) by positivity) (by linarith only [ha])
    linarith only [h₁,hf.step (by positivity : 0 < 2*A),hf.step ha]
  have hd : √(e/(27/8*A)) ≤ 11/20 * √(e/A) := by
    have ht : e/(27/8*A) = 8/27 * (e/A) := by ring
    rw [ht,sqrt_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_right (by
      nlinarith only [sq_sqrt (by norm_num : (0:ℝ) ≤ 8/27)]) (sqrt_nonneg _)
  have hh := mul_le_mul hd hu (add_nonneg zero_le_one ((hL _ (by positivity)).trans
    (hf.le (by positivity)))) (by positivity)
  unfold cost
  exact hh.trans (by linarith only [mul_nonneg (sqrt_nonneg (e/A)) hv])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Pairing.Wing
end
