module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Ordinary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Aligned
import Mathlib.Tactic.Linarith

/-! On a bounded final support the admitted weak price grows by strictly less than the power paid by the vanishing activity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.Decay

open Network Network.Flow Finset Filter
open Letter.Period.Magnetic.Placement (loss loss_nonneg)
open Precision.Raise (shrinkCost)
open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Topology

variable {κ : Type} {F : Frame κ} {η θ : Wide}
    {m M i j : ℕ} {A B r : ℝ}

local notation "W" => (width m:ℝ)
set_option maxHeartbeats 800000

def factor (F : Frame κ) (η : Wide) (m k : ℕ) :=
  exp (3*η.val) * shrinkCost F η (width m:ℝ)⁻¹ ^ k

theorem weak (hw : η.val ≤ θ.val) (hh : loss F θ.val ≤ 1) : loss F η.val ≤ 1 := by
  have hn := loss_nonneg F (zero_le_one : (0:ℝ) ≤ 1)
  rw [loss,one_mul] at hn
  exact (mul_le_mul_of_nonneg_right hw hn).trans hh

theorem shrink (hb : 2 ≤ W) (hh : loss F η.val ≤ 1) :
    shrinkCost F η W⁻¹ ∈ Set.Icc 1 W := by
  have hp : 0 < W := lt_of_lt_of_le zero_lt_two hb
  have hb₁ : 1 ≤ W := one_le_two.trans hb
  rw [shrinkCost,Real.inv_rpow hp.le,Real.rpow_neg hp.le,inv_inv]
  exact ⟨Real.one_le_rpow hb₁ (loss_nonneg F η.nonneg),
    (Real.rpow_le_rpow_of_exponent_le hb₁ hh).trans_eq (Real.rpow_one _)⟩

theorem factor_le (hb : 2 ≤ W) (he : η.val ≤ 1/10)
    (hh : loss F η.val ≤ 1) (hj : j ≤ i) :
    factor F η m j ≤ W^(2+i) := by
  have hx : exp (3*η.val) ≤ W^2 :=
    (Real.exp_le_exp.mpr (show 3*η.val ≤ 1 by linarith only [he])).trans
      (by nlinarith only [Real.exp_one_lt_three,hb])
  have hp := shrink hb hh
  rw [factor,pow_add]
  exact mul_le_mul hx ((pow_le_pow_left₀ (zero_le_one.trans hp.1) hp.2 _).trans
    (pow_le_pow_right₀ (one_le_two.trans hb) hj))
    (pow_nonneg (zero_le_one.trans hp.1) _) (sq_nonneg _)

theorem factor_zero (hb : 2 ≤ W) (hh : loss F η.val ≤ 1) (j : ℕ) :
    0 ≤ factor F η m j :=
  mul_nonneg (Real.exp_pos _).le (pow_nonneg (zero_le_one.trans (shrink hb hh).1) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.Decay
end
