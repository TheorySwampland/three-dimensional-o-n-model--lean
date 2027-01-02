module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Pair.Diagram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Reference.Frame
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! After changing the two units together, both reference legs
clear the insertion ball uniformly down to its own scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb.Axis

open Network Network.Flow
open QFTInfra.Foundation (Point radius)
open Relay.Era.Middle.Reference (localSphere)
open Lag.Puncture
open scoped Classical

variable {κ : Type} {F : Frame κ} {N : Tuning κ} {u v : ℤ} {x : Point 2}

theorem small (hf : Fit F) (ha : Room.Margins F N) (u v : ℤ) :
    F.protect * (unit F N u v).val < 1/4 ∧
    F.protect * (unit F N u v).val < (F.tone (v-u)).val := by
  have hp := (Room.of_fit hf).pos
  have ht : F.protect * (F.finer N.apart).val < 1/4 := by
    change F.protect * (F.period^N.apart)⁻¹ < _
    rw [← div_eq_mul_inv,div_lt_iff₀ (pow_pos F.period_pos _)]
    linarith only [ha.pair,hp]
  let d := (u-v).toNat
  have hd : (F.finer d).val ≤ (F.tone (v-u)).val := by
    change (F.period^d)⁻¹ ≤ F.period^(v-u)
    rw [← zpow_natCast,← zpow_neg]
    exact zpow_le_zpow_right₀ F.period_gt.le (by unfold d; omega)
  change F.protect * ((F.finer N.apart).val * (F.finer d).val) < _ ∧
    F.protect * ((F.finer N.apart).val * (F.finer d).val) < _
  rw [← mul_assoc]
  exact ⟨(mul_le_of_le_one_right (mul_pos hp (F.finer N.apart).property).le
    (F.finer_le d)).trans_lt ht,
    (mul_lt_of_lt_one_left (F.finer d).property (ht.trans (by norm_num))).trans_le hd⟩

theorem scaled (F : Frame κ) (u v : ℤ) (x : Point 2) (hx : 4*F.period^v ≤ radius x) :
    4*(F.tone (v-u)).val ≤ radius ((F.tone u).val⁻¹ • x) := by
  rw [Stress.Geometry.radius_smul (inv_pos.mpr (F.tone u).property).le]
  change 4 * F.period^(v-u) ≤ (F.period^u)⁻¹ * radius x
  rw [sub_eq_add_neg,zpow_add₀ F.period_pos.ne',zpow_neg,← mul_assoc,mul_comm]
  exact mul_le_mul_of_nonneg_left hx (inv_pos.mpr (zpow_pos F.period_pos u)).le

theorem shifted (F : Frame κ) (u : ℤ) (x : Point 2) :
    (F.tone u).val⁻¹ • (x - Tile.axis (F.tone u).val) =
      (F.tone u).val⁻¹ • x - Pi.single 0 1 := by
  rw [smul_sub]
  refine congrArg (fun z : Point 2 => (F.tone u).val⁻¹ • x - z) ?_
  funext k
  by_cases h : k = 0
  · subst k
    rw [Pi.smul_apply,Tile.axis,Pi.single_eq_same,Pi.single_eq_same,smul_eq_mul,inv_mul_cancel₀ (F.tone u).property.ne']
  rw [Pi.smul_apply,Tile.axis,Pi.single_eq_of_ne h,Pi.single_eq_of_ne h,smul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb.Axis
end
