module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Three
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Cost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The one-sided volume bound controls the entire past of every
row in the mass window. The density and charge estimates have a
common constant independent of the row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark

open Filter
open scoped Topology InnerProductSpace

open NonGaussian NonGaussian.Bridge
open StatisticalMechanics.PhaseDiagram
open Thermal.Length
open Record.Contact (Annulus Leg Table Nearby around clock unit window)
open scoped ENNReal Classical
variable {b : Band} {N i j k : ℕ} {V : Annulus} {x y z : Site}
    {K C A U c η H ε : ℝ}

local notation "ν" => XY.freeState b

open Critical (pointDecayConstant)
open Bridge.Chain.Adaptive (Record)
open NearLeg (width)
open NonGaussian.Qualification (amplitude)

private theorem weighted {x y a d M : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hd : 0 < d) (hM : 0 ≤ M) (h : x^3 * a^2 ≤ M * (y^3*d^2)) :
    (x/y)^(3/2:ℝ) * a ≤ Real.sqrt M * d := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity),show (3/2:ℝ)*↑(2:ℕ) = 3 by norm_num,
    Real.rpow_ofNat,div_pow,mul_pow,Real.sq_sqrt hM,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  exact h.trans_eq (by ring)

theorem envelope {M : ℝ} (hm : 0 ≤ M) (hw : Comparison 1 M)
    (hs : (2:ℝ)^j * m b ≤ 1) :
    width ν (3/2) j ≤ Real.sqrt M * leg b j := by
  have hb := Length.Return.Active.band b
  obtain ⟨i,hi,_,he⟩ := Long.Range.dyadicWeight_witness hb.amplitude_pos (3/2) j
  exact he.trans_le (weighted (by positivity) (by positivity)
    (leg_pos (in_band b.property).1 j) hm (hw b b.property i j hi hs))

theorem history {M : ℝ} (hd : Density 1 c) (hc : 0 < c)
    (hm : 0 ≤ M) (hw : Comparison 1 M) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ b : Band, ∀ j : ℕ, (2:ℝ)^j * m b ≤ 1 →
      Record (XY.freeState b) (3/2) D j := by
  let D := max (max 1 (Real.sqrt M)) (max c⁻¹ pointDecayConstant)
  have h₁ : 1 ≤ D := (le_max_left ..).trans (le_max_left ..)
  have h₂ : Real.sqrt M ≤ D := (le_max_right ..).trans (le_max_left ..)
  have h₃ : c⁻¹ ≤ D := (le_max_left ..).trans (le_max_right ..)
  have h₄ : pointDecayConstant ≤ D := (le_max_right ..).trans (le_max_right ..)
  refine ⟨D,h₁,fun b j hs => ?_⟩
  have hb := in_band b.property
  have ha := Length.Return.Active.band b
  refine ⟨h₁,fun i t ht => ?_,fun i t ht => ?_,fun i => ?_⟩
  · have h := Long.Range.dyadicWeight_scale (amplitude (XY.freeState b))
      (3/2) (show i ≤ j by omega)
    rw [show (2:ℝ)^j/2^i = 2^t by rw [← ht,pow_add]; field_simp] at h
    exact h.trans ((mul_le_mul_of_nonneg_left
      ((envelope hm hw hs).trans (mul_le_mul_of_nonneg_right h₂
        (leg_pos hb.1 j).le)) (by positivity)).trans_eq (by rw [mul_left_comm,mul_assoc];rfl))
  · have h := mono hb (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show i ≤ j by omega))
    have hx := (le_inv_mul_iff₀ hc).mpr
      (hd b b.property (2^j) (one_le_pow₀ one_le_two) (by simpa using hs))
    have hD := hx.trans (mul_le_mul_of_nonneg_right h₃ (ha.axial_pos _).le)
    refine le_trans ?_ (show ((2:ℝ)^t)^3 * (D * Threshold.axial (XY.freeState b) (2^j)) ≤
      D * ((2:ℝ)^t)^3 * Threshold.axial (XY.freeState b) (2^j) by exact le_of_eq (by ring))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hD (by positivity))
    refine (div_le_div_of_nonneg_right h (by positivity : (0:ℝ) ≤ ((2^i:ℕ):ℝ)^3)).trans ?_
    change _ ≤ _ * (X b (2^j) / ((2^j:ℕ):ℝ)^3)
    push_cast
    rw [show (2:ℝ)^j = 2^i * 2^t by rw [← pow_add,ht]]
    field_simp
    exact le_rfl
  · exact (Scaling.Record.Axis.regular_upper ha.regular (one_le_pow₀ one_le_two)).trans
      (mul_le_mul_of_nonneg_right h₄ (ha.A_pos (by positivity)).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark
end
