module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Noise.Rough
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The number of child cells is exactly the cube of the block
width. The accumulated sampling cost is bounded by a fixed
multiple of the width to the power four times the magnetic
dimension minus three. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Noise

open Filter StatisticalMechanics.PhaseDiagram.Pressure
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Topology

variable (B J : Type) [Fintype B] [Fintype J]

def constant (L : ℝ) :=
  16 * (Fintype.card B * L)^2 * Fintype.card J + 144 * (Fintype.card B * L)^2

def height (W Δ : ℝ) (m : ℕ) :=
  W / (width m:ℝ)^3 * (width m:ℝ)^Δ

private theorem cost (I : Type) [Fintype I] (L b : ℝ) (hi : 1 ≤ (Fintype.card I:ℝ)) :
    fee B J I L b * Fintype.card I ≤
      constant B J L * (b^4 * (Fintype.card I:ℝ)^3) := by
  let K := (Fintype.card B * L)^2
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hi (by decide : 2 ≤ 3))
    (show 0 ≤ 144*K*b^4 by unfold K; positivity)
  unfold K at h
  unfold fee linear single charge constant
  linarith only [h]

private theorem exponent (W Δ : ℝ) {x : ℝ} (hx : 0 < x) :
    (W / x^3 * x^Δ)^4 * (x^3)^3 = W^4 * x^(-(3-4*Δ)) := by
  have he : (x^Δ)^4 = x^(4*Δ) := by
    rw [mul_comm (4:ℝ),← Real.rpow_mul_natCast hx.le]
    norm_num
  rw [mul_pow,he,neg_sub,Real.rpow_sub hx,
    show (3:ℝ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast]
  field_simp

theorem decay (L W : ℝ) {Δ η : ℝ} (hΔ : Δ < 3/4) (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, fee B J ↥(box m) L (height W Δ m) * Fintype.card ↥(box m) ≤ η := by
  have hw : Tendsto width atTop atTop :=
    tendsto_atTop_mono (fun m => show m ≤ width m by unfold width; omega) tendsto_id
  have ht := ((tendsto_rpow_neg_atTop (show 0 < 3 - 4*Δ by linarith only [hΔ])).comp
    (tendsto_natCast_atTop_atTop.comp hw)).const_mul (constant B J L * W^4)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_le_const hη] with m hm
  have he : (Fintype.card ↥(box m):ℝ) = (width m:ℝ)^3 := by
    rw [Fintype.card_coe,box_card,Nat.cast_pow]
    rfl
  have hi : 1 ≤ (Fintype.card ↥(box m):ℝ) := by
    rw [he,← Nat.cast_pow]
    exact_mod_cast (show 0 < (width m)^3 from pow_pos (width_pos _) 3)
  refine (cost B J _ _ _ hi).trans ?_
  rw [he,height,exponent _ _ (Nat.cast_pos.mpr (width_pos m)),← mul_assoc]
  exact hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Noise
end
