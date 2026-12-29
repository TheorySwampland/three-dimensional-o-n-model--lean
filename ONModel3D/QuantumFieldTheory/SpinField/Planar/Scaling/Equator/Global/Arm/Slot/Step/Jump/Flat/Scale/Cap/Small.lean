module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Cap.Small.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Pose.Read
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith

/-! Away from the two tips, the aligned straight segment controls the cap pressure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Cap

open MeasureTheory Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {M A b t : ℝ}

theorem small (hs : StripEntropy S M) (he : ExteriorDecay S) (hA : 0 < A)
    (hb : b ∈ Ioc (0:ℝ) (1/100)) (ht : t ∈ Icc (1/10:ℝ) (1/5))
    {N v : ℝ} (hN : 10*A ≤ N) (hv : v ∈ Ioo (2*A) N) :
    |Pose.H S b (b*A) N t v| ≤ Erase.B S (min v (N-v)/2) := by
  have hpos : 0 < N := (mul_pos (by norm_num) hA).trans_le hN
  have hr := mul_pos hb.1 hA
  have hs₁ : b/10 ≤ sin b := by
    refine le_trans ?_ (Real.mul_le_sin hb.1.le (by linarith only [hb.2,Real.pi_gt_three]))
    rw [div_eq_mul_one_div, mul_comm b]
    apply mul_le_mul_of_nonneg_right _ hb.1.le
    rw [div_le_div_iff₀ (by norm_num : 0 < (10:ℝ)) Real.pi_pos]
    linarith only [Real.pi_lt_four]
  have hh : b*A ≤ N*sin b := by
    linarith only [mul_le_mul_of_nonneg_left hN hb.1.le,
      mul_le_mul_of_nonneg_left hs₁ hpos.le]
  rw [Pose.read_eq S hb ⟨by linarith only [hb.2,ht.1],ht.2⟩ hr hh]
  exact chart_small hs he hr hb ht ⟨(by linarith only [hv.1,hA]),hv.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Cap
end
