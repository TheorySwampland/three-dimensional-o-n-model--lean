module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Converting the first and higher Fourier terms to the same
physical scale as the even term. The first uses only a lower bound
for the first harmonic and an upper bound for the second. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay

open MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open NonGaussian.Threshold (axial axial_pos axial_antitone)
open NonGaussian.Qualification (amplitude amplitude_pos)
open Plan.Scale

variable {ν : State} {l d : ℕ} {t w A B H K : ℝ}

theorem cross_cost (hν : IsFreeBoundaryState betaChi ν)
    (ht : 0 < t) (hk : 0 ≤ K) (hb : 0 ≤ B)
    (hl : leg ν d / leg ν l ≤ H * t)
    (hu : w ≤ K * (amplitude ν d / amplitude ν l)) :
    w / t ^ 2 * (B * (amplitude ν d / amplitude ν l)) ≤
      K * H ^ 2 * B * cost ν l d := by
  have hv := leg_pos hν l
  have hd := leg_pos hν d
  have hp := div_pos (amplitude_pos hν d) (amplitude_pos hν l)
  have he : 1 / t ≤ H * leg ν l / leg ν d := by
    rw [div_le_div_iff₀ ht hd]
    rw [div_le_iff₀ hv] at hl
    linarith only [hl]
  let r := amplitude ν d / amplitude ν l
  calc
    _ = w * (B * r) * (1 / t) ^ 2 := by unfold r; ring
    _ ≤ K * r * (B * r) * (H * leg ν l / leg ν d) ^ 2 := by
      have hr : 0 < r := hp
      exact mul_le_mul (mul_le_mul_of_nonneg_right hu (by positivity))
        (pow_le_pow_left₀ (by positivity) he 2) (sq_nonneg _) (by positivity)
    _ = _ := by
      rw [div_pow, mul_pow, leg_sq hν, leg_sq hν]
      unfold cost r
      ring

theorem high_cost (hν : IsFreeBoundaryState betaChi ν)
    (hd : l ≤ d) (hw : 0 ≤ w)
    (hu : w ≤ K * (amplitude ν d / amplitude ν l)) :
    w ^ 2 ≤ K ^ 2 * cost ν l d := by
  refine (pow_le_pow_left₀ hw hu 2).trans ?_
  rw [mul_pow, cost, ← mul_assoc]
  exact le_mul_of_one_le_right (by positivity)
    ((one_le_div (axial_pos hν d)).mpr (axial_antitone hν hd))

def factor (A B H K : ℝ) := 72 * A + 144 * K * H ^ 2 * B + 1440 * K ^ 2

theorem factor_nonneg (ha : 0 ≤ A) (hb : 0 ≤ B) (hk : 0 ≤ K) :
    0 ≤ factor A B H K := by unfold factor; positivity

theorem total_cost (hν : IsFreeBoundaryState betaChi ν)
    (hd : l ≤ d) (ht : 0 < t) (hw : 0 ≤ w) (hk : 0 ≤ K) (hb : 0 ≤ B)
    (hl : leg ν d / leg ν l ≤ H * t)
    (hu : w ≤ K * (amplitude ν d / amplitude ν l)) (A : ℝ) :
    3 * 24 * (A * cost ν l d) + 3 * (48 * (w / t ^ 2)) * (B * (amplitude ν d / amplitude ν l)) +
      3 * (480 * w ^ 2) ≤ factor A B H K * cost ν l d := by
  unfold factor
  linarith only [cross_cost hν ht hk hb hl hu, high_cost hν hd hw hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay
end
