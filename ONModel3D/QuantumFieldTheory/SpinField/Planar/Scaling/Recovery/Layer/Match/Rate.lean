module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.ErrorMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The finite graph inputs to the angular comparison imply the
moment estimates at arbitrary pairs of sufficiently separated radii.
The extra power is paid only at the radius of cancellation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match

open MeasureTheory StatisticalMechanics LayerBridge.Surface
open Scaling.Equator.Window.Ramp.Budget.Trial.Relay
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale
open NonGaussian (betaChi)
open NonGaussian.Threshold (axial axial_pos)
open NonGaussian.Qualification (amplitude)

variable {ν μ π : State} {o : Site} {l d : ℕ} {α C K A B : ℝ}

theorem first_small (a : Growth ν α C) (hl : 1 ≤ l) (hd : l ≤ d)
    (h : 16 * K^2 * C ≤ (d:ℝ)/l) :
    K * leg ν d / leg ν l ≤ 1/4 := by
  have hl' : 0 < (l : ℝ) := Nat.cast_pos.mpr hl
  have hp : 1 ≤ (d:ℝ)/l := (one_le_div hl').mpr (by exact_mod_cast hd)
  have hu : (d:ℝ)/l ≤ ((d:ℝ)/l)^(1+α) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hp
      (le_add_of_nonneg_right a.pos.le : (1:ℝ) ≤ 1 + α)
  have hv : 16 * K^2 ≤ axial ν l / axial ν d :=
    le_of_mul_le_mul_left ((mul_comm _ _).trans_le (h.trans
      (hu.trans (a.magnetic _ _ hl hd)))) a.constant_pos
  rw [le_div_iff₀ (axial_pos a.free d)] at hv
  rw [div_le_iff₀ (leg_pos a.free _)]
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (leg_pos a.free _).le)
  rw [mul_pow,mul_pow,leg_sq a.free,leg_sq a.free]
  linarith only [hv]

theorem cost_gain (a : Growth ν α C) (hl : 1 ≤ l) (hd : l ≤ d) :
    cost ν l d ≤ (axial ν d / axial ν l) * (C / ((d:ℝ)/l)^α)^2 := by
  have hl' : 0 < (l : ℝ) := Nat.cast_pos.mpr hl
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr (hl.trans hd)
  have hu : relative ν d / relative ν l ≤ C / ((d:ℝ)/l)^α := by
    rw [div_le_div_iff₀ (relative_pos a.free _) (by positivity)]
    have h := a.gain _ _ hl hd
    rw [← mul_div_assoc,le_div_iff₀ (relative_pos a.free _)] at h
    exact (mul_comm _ _).trans_le h
  have hx := axial_pos a.free d
  have hy := axial_pos a.free l
  calc
    _ = axial ν d / axial ν l * (relative ν d / relative ν l)^2 := by
      rw [relative_ratio,cost]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_pos (relative_pos a.free _) (relative_pos a.free _)).le hu 2)
      (div_pos hx hy).le

theorem axial_ratio (a : Growth ν α C) (hl : 1 ≤ l) (hd : l ≤ d) :
    axial ν l / axial ν d ≤ C^2 * ((d:ℝ)/l)^2 := by
  have hl' : 0 < (l : ℝ) := Nat.cast_pos.mpr hl
  have hp : 1 ≤ (d:ℝ)/l := (one_le_div hl').mpr (by exact_mod_cast hd)
  have h := (Real.one_le_rpow hp a.pos.le).trans (a.gain l d hl hd)
  rw [relative_ratio,← mul_div_assoc,one_le_div (div_pos (axial_pos a.free _)
    (axial_pos a.free _))] at h
  have hc := a.constant_pos
  have h₁ : ((d:ℝ)/l)^(3/2-α) ≤ ((d:ℝ)/l)^2 := by
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hp
      (show (3:ℝ)/2-α ≤ ((2:ℕ):ℝ) by push_cast; linarith only [a.pos])
  exact h.trans ((mul_le_mul_of_nonneg_left ((a.harmonic l d hl hd).trans
    (mul_le_mul_of_nonneg_left h₁ hc.le)) hc.le).trans_eq (by ring))

def price (A B C K : ℝ) := factor A B (16384 * C ^ 2) K

theorem of_rates (a : Growth ν α C) (hl : 1 ≤ l) (hd : l ≤ d)
    (hμ : FreeReference ν μ (move o (box d))) (hπ : Updates betaChi (move o (box d)) π)
    (hk : 0 ≤ K) (h : 16 * K^2 * C ≤ (d:ℝ)/l)
    (h₁ : FirstRate ν o l d K) (h₂ : SecondRate ν o l d K)
    (he : EvenBounds ν μ π o l d 2 A B) :
    WallBound betaChi μ π (move o (box l)) (move o (box d))
      (K * leg ν d / leg ν l) (price A B C K * cost ν l d) := by
  have hw := h₁.actual μ hd
  have hs := first_small a hl hd h
  have ht : harmonic betaChi μ (move o (box d)) (move o (box l)) 1 ≤ 1/16 := by
    linarith only [hw,hs]
  have hi := cube_inside o hd
  have hu := hμ.wire_le hi (ht.trans (by norm_num))
  exact ⟨hπ,(hμ.inside _ hi).window,hi,hμ.invariant _ hi,
    fun y i => (hu y i).trans hw,fun y i => ((hu y i).trans hw).trans hs,
    hμ.signal_le hi (first_pos a hl hd hμ),
    mul_nonneg (factor_nonneg he.nonneg.1 he.nonneg.2 hk) (cost_nonneg a.free _ _),
    full_moment a hl hd hμ even_two (by decide) ht hk (h₂.actual μ hd) he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match
end
