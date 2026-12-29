module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Table
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An exterior test with a prescribed low projection isolates one
energy. Every remaining coefficient is estimated in the ordinary
radial norm at the same positive spectral gap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low

open Critical Stress
open Stress.Insertion.Radial (flow UnitRadius Eigen flow_symm)
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ d α t r b : ℝ} {s : Radial.System Q Δ}
    {w X Y : space Q Δ}

theorem estimate (hg : Annulus.Gap s α)
    (hw : Eigen (magneticExtension (normalizedKernel Q)) Δ d w)
    (hy : Y - w ∈ (band Q Δ)ᗮ) (ht : UnitRadius t) (hb : 0 < b) (hr : r = b*t) :
    |b^d * ⟪X,flow (magneticExtension (normalizedKernel Q)) Δ t Y⟫ -
      r^d * ⟪X,w⟫| ≤ r^d * t^(α-d) * ‖X‖ * ‖Y-w‖ := by
  let T := flow (magneticExtension (normalizedKernel Q)) Δ t
  have hh : Y - w ∈ (Stress.Insertion.Radial.Band
      (magneticExtension (normalizedKernel Q)) Δ α)ᗮ := by
    rw [hg.2]
    exact hy
  have he := Multiple.Expansion.orthogonal_decay s.geometry.conformal s.geometry.bounded
    (show 0 ≤ α by linarith only [hg.1]) ht hh
  have hn : |⟪X,T (Y-w)⟫| ≤ ‖X‖ * (t^α * ‖Y-w‖) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))
  have h₁ : r^d * ⟪X,w⟫ = b^d * ⟪X,T w⟫ := by
    rw [hr,Real.mul_rpow hb.le ht.1.le,show T w = _ from hw t ht,
      real_inner_smul_right,mul_assoc]
  have h₂ : r^d * t^(α-d) = b^d * t^α := by
    rw [hr,Real.mul_rpow hb.le ht.1.le,mul_assoc,← Real.rpow_add ht.1,
      add_sub_cancel]
  rw [h₁,← mul_sub,← inner_sub_right,← map_sub,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hb d),h₂]
  refine (mul_le_mul_of_nonneg_left hn (Real.rpow_nonneg hb.le _)).trans_eq ?_
  ring

theorem uniform (hg : Annulus.Gap s α)
    (hw : Eigen (magneticExtension (normalizedKernel Q)) Δ d w) (hd : d ≤ 3)
    (hy : Y - w ∈ (band Q Δ)ᗮ) (ht : UnitRadius t) (hb : 0 < b)
    (hr : r = b*t) (hr' : 1 ≤ r) :
    |b^d * ⟪X,flow (magneticExtension (normalizedKernel Q)) Δ t Y⟫| ≤
      (‖w‖+‖Y-w‖) * r^3 * ‖X‖ := by
  have hu : r^d ≤ r^3 := by
    simpa only [show (3:ℝ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast] using
      Real.rpow_le_rpow_of_exponent_le hr' hd
  have hv : t^(α-d) ≤ 1 := Real.rpow_le_one ht.1.le ht.2
    (sub_nonneg.mpr (hd.trans hg.1.le))
  have hr₀ := zero_le_one.trans hr'
  have h₁ : r^d * t^(α-d) ≤ r^3 :=
    (mul_le_of_le_one_right (Real.rpow_nonneg hr₀ _) hv).trans hu
  have h₂ : |r^d * ⟪X,w⟫| ≤ r^3 * (‖X‖ * ‖w‖) := by
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg hr₀ _)]
    exact mul_le_mul hu (abs_real_inner_le_norm ..) (abs_nonneg _) (by positivity)
  have hi (a b : ℝ) : |a| ≤ |a-b|+|b| := by
    simpa only [sub_add_cancel] using abs_add_le (a-b) b
  refine (hi _ (r^d*⟪X,w⟫)).trans ?_
  exact (add_le_add ((estimate hg hw hy ht hb hr).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
      (norm_nonneg _))) h₂).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low
end
