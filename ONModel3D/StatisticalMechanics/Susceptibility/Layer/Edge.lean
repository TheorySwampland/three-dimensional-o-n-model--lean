module

public import ONModel3D.StatisticalMechanics.Susceptibility.Layer.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Cone.Displacement

/-! A short reflected displacement contributes one power of the distance
to the face. Keep the box sum at that distance for the plate estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Layer

open QuantumFieldTheory.SpinField
open NonGaussian.Bridge.Prediction (Side)
open NonGaussian.Threshold (free_at_chi)
open Critical (pointDecayConstant pointDecayConstant_pos)
open Planar.Scaling.Endpoint (layer mirror mirror_norm layer_lower)
open Planar.IntegerCharge.Growth.Stop (sink)
open Directional (adjacent)
open Moment (X)
open Mask (G density amplitude edge)

variable {R : ℕ} {x y : Site}

def slope : ℝ := 2 * (5 * 16 * pointDecayConstant * 32^3)

theorem slope_pos : 0 < slope := by
  have := pointDecayConstant_pos
  unfold slope
  positivity

theorem gradient (hR : 16 ≤ R) (e : Side) (hx : x ∈ box R)
    (h : 80 * (layer R e x + 1) < R) :
    G x - G (mirror R e x) ≤ slope * ((↑(layer R e x + 1 : ℕ) : ℝ) / R) * density R := by
  have hp : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hn : 80 * ((layer R e x : ℝ) + 1) < R := by exact_mod_cast h
  have hw : ‖mirror R e x - x‖ ≤ (R : ℝ) / 40 := by
    rw [mirror_norm e hx]
    linarith only [hn]
  have hx' : 3 / 4 * (R : ℝ) ≤ ‖x‖ := by linarith only [hn, layer_lower e hx, hp]
  have hd := NonGaussian.Threshold.Cone.displacement free_at_chi hR hx' hw
  rw [add_sub_cancel, abs_sub_comm, mirror_norm e hx] at hd
  refine ((le_abs_self _).trans hd).trans_eq ?_
  change _ * _ * density R = _
  rw [slope, Nat.cast_add, Nat.cast_one]
  ring

theorem deep_edge (hR : 0 < R) (e : Side) (hx : x ∈ box R) (hy : y ∈ adjacent x)
    (h : R ≤ 80 * (layer R e x + 1)) :
    edge R e x y ≤ pointDecayConstant ^ 2 * 80 ^ 3 * (density R ^ 2 * G x) := by
  have h₁ := mul_le_mul (sub_le_self (G x) (G_nonneg (mirror R e x)))
    (deep_leg hR e hx hy h) (G_nonneg _) (G_nonneg _)
  have h₂ := pointDecayConstant_pos
  have h₃ := density_nonneg R
  have h₄ := G_nonneg x
  exact (mul_le_mul h₁ (sink_leg hR hx hy) (G_nonneg _) (by positivity)).trans_eq (by ring)

theorem amplitude_sq (R : ℕ) : amplitude R ^ 2 = X R ^ 2 / (R : ℝ) ^ 3 := by
  rw [amplitude, div_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

theorem shallow_edge (hR : 16 ≤ R) (e : Side) (hx : x ∈ box R) (hy : y ∈ adjacent x)
    (h : 80 * (layer R e x + 1) < R) :
    let d := layer R e x + 1
    edge R e x y ≤ pointDecayConstant ^ 2 * slope * (amplitude R ^ 2 *
      (X d / ((R : ℝ)^4 * (d : ℝ)^2))) := by
  let d := layer R e x + 1
  have hd : 0 < d := Nat.succ_pos _
  have hr : 0 < R := by omega
  have hc := pointDecayConstant_pos
  have hs := slope_pos
  have ha := density_nonneg R
  have hb := density_nonneg d
  have h₁ := mul_le_mul (gradient hR e hx h) (mirror_leg e hx hy hd le_rfl)
    (G_nonneg _) (by positivity)
  refine (mul_le_mul h₁ (sink_leg hr hx hy) (G_nonneg _) (by positivity)).trans_eq ?_
  rw [amplitude_sq, density, density]
  unfold d
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Layer
end
