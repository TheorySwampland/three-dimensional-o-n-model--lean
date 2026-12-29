module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Noise.Variance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Definition
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The mean private fluctuation costs the square root of the number
of child cells. After summing the slot bounds the resulting powers
of the coarse width are both negative when the dimension is below 3/4. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Private

open Filter Recovery.Letter
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open UniqueCFT.Report (Law)
open scoped Topology

def fee (k : ℕ) (L W Δ : ℝ) (m : ℕ) : ℝ :=
  let b : ℝ := width m
  let B := b^Δ * (W/b^3)
  2*L*B*(Real.sqrt ((k:ℝ)*(4*(b^3*B^2))) + 2*B) * b^3

theorem fee_nonneg (k : ℕ) {L W : ℝ} (hL : 0 ≤ L) (hW : 0 ≤ W) (Δ : ℝ) (m : ℕ) :
    0 ≤ fee k L W Δ m := by
  have hb : 0 < (width m:ℝ) := Nat.cast_pos.mpr (width_pos _)
  unfold fee
  dsimp only
  positivity

private theorem fee_expansion (k : ℕ) (L : ℝ) {W : ℝ} (hW : 0 ≤ W) (Δ : ℝ) (m : ℕ) :
    fee k L W Δ m =
      2*L*W^2*Real.sqrt (4*(k:ℝ)) * (width m:ℝ)^(2*Δ-3/2) +
        4*L*W^2 * (width m:ℝ)^(2*Δ-3) := by
  let x : ℝ := width m
  let B := x^Δ*(W/x^3)
  have hx : 0 < x := Nat.cast_pos.mpr (width_pos _)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hrootx : Real.sqrt (x^3) = x^((3:ℝ)/2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast x 3,← Real.rpow_mul hx.le]
    norm_num
  have hroot : Real.sqrt ((k:ℝ)*(4*(x^3*B^2))) =
      Real.sqrt (4*(k:ℝ)) * x^((3:ℝ)/2) * B := by
    rw [show (k:ℝ)*(4*(x^3*B^2)) = (4*(k:ℝ))*(x^3*B^2) by ring,
      Real.sqrt_mul (by positivity : 0 ≤ 4*(k:ℝ)),Real.sqrt_mul (pow_nonneg hx.le _),
      hrootx,Real.sqrt_sq hB,← mul_assoc]
  have hp : x^Δ * x^Δ = x^(2*Δ) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  have hB₂ : B^2*x^3 = W^2*x^(2*Δ-3) := by
    calc
      _ = W^2*(x^Δ*x^Δ)/x^3 := by dsimp [B]; field_simp
      _ = _ := by
        rw [hp,Real.rpow_sub hx,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast,
          mul_div_assoc]
  have hB₁ : x^((3:ℝ)/2)*(B^2*x^3) = W^2*x^(2*Δ-3/2) := by
    rw [hB₂,mul_left_comm (x^((3:ℝ)/2)),← Real.rpow_add hx]
    congr 2
    ring
  calc
    _ = 2*L*Real.sqrt (4*(k:ℝ)) * (x^((3:ℝ)/2)*(B^2*x^3)) + 4*L*(B^2*x^3) := by
      change 2*L*B*(Real.sqrt ((k:ℝ)*(4*(x^3*B^2)))+2*B)*x^3 = _
      rw [hroot]
      ring
    _ = _ := by
      rw [hB₁,hB₂]
      change _ = 2*L*W^2*Real.sqrt (4*(k:ℝ))*x^(2*Δ-3/2) + 4*L*W^2*x^(2*Δ-3)
      ring

theorem fee_zero (k : ℕ) (L W : ℝ) {Δ : ℝ} (hΔ : Δ < 3/4) (hW : 0 ≤ W) :
    Tendsto (fee k L W Δ) atTop (𝓝 0) := by
  have hw : Tendsto (fun m => (width m:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun m => show m ≤ width m by unfold width; omega) tendsto_id)
  have h₁ := ((tendsto_rpow_neg_atTop (show 0 < 3/2-2*Δ by linarith)).comp hw).const_mul
    (2*L*W^2*Real.sqrt (4*(k:ℝ)))
  have h₂ := ((tendsto_rpow_neg_atTop (show 0 < 3-2*Δ by linarith)).comp hw).const_mul (4*L*W^2)
  have ht := h₁.add h₂
  rw [mul_zero,mul_zero,add_zero] at ht
  exact ht.congr fun m => by simp only [Function.comp_apply,neg_sub,fee_expansion k L hW Δ m]

theorem fee_bound {A J : Type} [Fintype A] [Fintype J] {m : ℕ} {L W Δ : ℝ}
    (p : ↥(box m) → Law A) (w : J → ↥(box m) → ℝ) (H : J → A → ℝ)
    (hL : 0 ≤ L) (hW : 0 ≤ W)
    (hw : ∀ j i, |w j i| ≤ (width m:ℝ)^Δ * (W/(width m:ℝ)^3))
    (hH : ∀ j a, |H j a| ≤ 1) :
    let b : ℝ := width m
    let B := b^Δ * (W/b^3)
    2*L*B*(Noise.size p (Noise.column w H)+2*B)*b^3 ≤ fee (Fintype.card J) L W Δ m := by
  let b : ℝ := width m
  let B := b^Δ*(W/b^3)
  have hb : 0 < b := Nat.cast_pos.mpr (width_pos _)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hc : (Fintype.card ↥(box m):ℝ) = b^3 := by
    rw [Fintype.card_coe,box_card,Nat.cast_pow]
    rfl
  have hs := Noise.size_sq p w H hw hH
  rw [hc] at hs
  have hsize : Noise.size p (Noise.column w H) ≤ Real.sqrt ((Fintype.card J:ℝ)*(4*(b^3*B^2))) :=
    (Real.le_sqrt (Noise.size_nonneg p _) (by positivity)).mpr hs
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add hsize le_rfl) (by positivity)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Private
end
