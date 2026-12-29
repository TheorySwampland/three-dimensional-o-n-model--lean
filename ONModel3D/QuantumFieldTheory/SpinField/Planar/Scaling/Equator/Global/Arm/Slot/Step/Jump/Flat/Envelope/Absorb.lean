module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Bootstrap.Weighted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A second dyadic discount gives the same supremum. Thus taking the
envelope preserves the one-half coefficient in the opening estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Envelope

open Set Loop.Reverse.Bootstrap

theorem absorb {f v : ℝ → ℝ} {C : ℝ} (hf : FiniteWeight f) (hv : FiniteWeight v)
    (hC : 0 ≤ C) (hb : ∀ r > (0:ℝ), f r ≤ C * (1 + v r) + (1/2)*future f r) :
    ∀ r > (0:ℝ), future f r ≤ 2*C*(1+future v r) := by
  intro r hr
  have hu : future f r ≤ C * (1 + future v r) + (1/2)*future f r := by
    refine csSup_le (range_nonempty _) ?_
    rintro _ ⟨n,rfl⟩
    have hw : 0 ≤ (4/5:ℝ)^n := by positivity
    have hd : (4/5:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    refine (mul_le_mul_of_nonneg_left (hb _ (by positivity)) hw).trans ?_
    rw [mul_add, mul_left_comm _ C, mul_left_comm _ (1/2:ℝ), mul_add, mul_one]
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add hd (hv.entry hr n)) hC)
      (mul_le_mul_of_nonneg_left (hf.shift hr n) (by norm_num))
  linarith only [hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Envelope
end
