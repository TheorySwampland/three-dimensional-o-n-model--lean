module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Size
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Fit the enlarged physical boxes inside a fixed small power of the inverse scale, uniformly in the physical sensor radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Finset Filter Meet MeasureTheory StatisticalMechanics Reference
open Carrier.Tier (Route coarse duo Masks)
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Restart (Repeated)
open UniqueCFT.Report (Law)
open scoped Classical Topology
local notation "Ω" => SpinConfiguration 2
open Stress.Fixed.Construction.Mesh.Root
open Block (width region)
open Recovery.Layer.Band.Tree (grouped child child_mem combine)
open Real

def spacing (e d : ℝ) := ⌈(d^(-e))^2⌉₊

def quota (M : ℕ) := 36*(6*M+2)

variable {l h M : ℕ} {d e C x : ℝ}

/-- The true wall has a buffer that is a factor of at least d⁻ᵉ wider than the observed region. -/
theorem wall (hd : 0 < d) (hh : 1 ≤ h) (hu : 32*((h:ℝ)+1)*d^e ≤ 1) (l : ℕ) :
    ∃ L : ℕ, 2*combine h l ≤ L ∧ (combine h l:ℝ)/(L:ℝ) ≤ d^e ∧
      8*(L:ℝ) < (width l:ℝ)*spacing e d := by
  let x := d^(-e)
  have hx : 0 < x := rpow_pos_of_pos hd _
  have hv : 32*((h:ℝ)+1) ≤ x := by
    dsimp only [x]
    rw [Real.rpow_neg hd.le,← one_div,le_div_iff₀ (rpow_pos_of_pos hd _)]
    exact hu
  have hx₂ : 2 ≤ x := by linarith only [hv,Nat.cast_nonneg (α := ℝ) h]
  have hk : x ≤ (⌈x⌉₊:ℝ) := Nat.le_ceil _
  have hk' : (⌈x⌉₊:ℝ) ≤ 2*x := (Nat.ceil_lt_add_one hx.le).le.trans (by linarith only [hx₂])
  have hr : 0 < combine h l :=
    Nat.lt_of_lt_of_le (Nat.mul_pos hh (Block.width_pos l)) (Nat.le_add_right _ _)
  have h₂ : 2 ≤ ⌈x⌉₊ := by exact_mod_cast hx₂.trans hk
  refine ⟨combine h l * ⌈x⌉₊,?_,?_,?_⟩
  · rw [mul_comm 2]
    exact Nat.mul_le_mul_left _ h₂
  · have hq : 1 ≤ d^e*(⌈x⌉₊:ℝ) := by
      have he : d^e*x = 1 := by rw [show x = d^(-e) from rfl,← rpow_add hd,add_neg_cancel,rpow_zero]
      exact he.symm.trans_le (mul_le_mul_of_nonneg_left hk (rpow_nonneg hd.le _))
    have hL := Nat.mul_pos hr (show 0 < ⌈x⌉₊ by omega)
    rw [div_le_iff₀ (Nat.cast_pos.mpr hL),Nat.cast_mul]
    simpa only [mul_left_comm, mul_assoc, mul_comm] using
      le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) (combine h l)) hq
  have hw : 0 < (width l:ℝ) := Nat.cast_pos.mpr (Block.width_pos _)
  have hrw : (combine h l:ℝ) ≤ ((h:ℝ)+1)*(width l:ℝ) := by
    have hw' : l ≤ width l := by unfold width; omega
    simp only [combine,Nat.cast_add,Nat.cast_mul,add_mul,one_mul]
    exact add_le_add le_rfl (Nat.cast_le.mpr hw')
  have hh' : 16*((h:ℝ)+1) < x := by linarith only [hv,Nat.cast_nonneg (α := ℝ) h]
  rw [Nat.cast_mul]
  calc
    _ ≤ 8*(((h:ℝ)+1)*(width l:ℝ)*(2*x)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hrw hk' (Nat.cast_nonneg _) (by positivity)) (by norm_num)
    _ = (width l:ℝ)*(16*((h:ℝ)+1)*x) := by ring
    _ < (width l:ℝ)*x^2 := mul_lt_mul_of_pos_left
      (by rw [sq]; exact mul_lt_mul_of_pos_right hh' hx) hw
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil (x^2)) hw.le

theorem quota_cost (M : ℕ) (hd : 0 < d) (hd' : d ≤ 1/2)
    (hC : 0 < C) (hc : C*d^(1/36:ℝ) ≤ 1) (hx : 0 ≤ x) (hx' : x ≤ d^(-(1/9:ℝ))) :
    (x*(C*d^(1/6:ℝ)))^quota M ≤ d^(6*(M:ℝ)+1)/2 := by
  have hi : x*(C*d^(1/6:ℝ)) ≤ d^(1/36:ℝ) := by
    refine (mul_le_mul_of_nonneg_right hx' (by positivity)).trans ?_
    calc
      _ = (C*d^(1/36:ℝ))*d^(1/36:ℝ) := by
        rw [mul_left_comm,mul_assoc C,← rpow_add hd,← rpow_add hd]
        norm_num
      _ ≤ _ := mul_le_of_le_one_left (rpow_nonneg hd.le _) hc
  refine (pow_le_pow_left₀ (by positivity) hi _).trans ?_
  rw [← Real.rpow_mul_natCast hd.le,show (1/36:ℝ)*(quota M:ℝ) = (6*(M:ℝ)+1)+1 by
    unfold quota
    push_cast
    ring,Real.rpow_add hd,Real.rpow_one]
  simpa only [mul_one_div] using
    mul_le_mul_of_nonneg_left hd' (rpow_nonneg hd.le (6*(M:ℝ)+1))

theorem spacing_small (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ((k*volume (spacing (ε/20) d):ℕ):ℝ) ≤ d^(-(ε/2)) := by
  have ha := (Poly.const (show 0 ≤ (k:ℝ)*125 by positivity)).absorb (show 0 < ε/5 by positivity)
  filter_upwards [close_to_zero one_pos,ha] with d hd hc
  let x := d^(-(ε/20))
  have hx : 1 ≤ x := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd.1 hd.2.le
    (by linarith only [hε])
  have hx' : 1 ≤ x^2 := one_le_pow₀ hx
  have hk : 2*(spacing (ε/20) d:ℝ)+1 ≤ 5*x^2 := by
    change 2*(⌈x^2⌉₊:ℝ)+1 ≤ 5*x^2
    linarith only [Nat.ceil_lt_add_one (sq_nonneg x),hx']
  unfold volume
  push_cast
  calc
    _ ≤ (k:ℝ)*(5*x^2)^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hk _) (Nat.cast_nonneg _)
    _ = ((k:ℝ)*125*d^(ε/5))*d^(-(ε/2)) := by
      rw [mul_assoc ((k:ℝ)*125),← rpow_add hd.1,mul_pow,← pow_mul]
      unfold x
      rw [← Real.rpow_mul_natCast hd.1.le,show -(ε/20)*(↑(2*3:ℕ):ℝ) = ε/5 + -(ε/2) by push_cast; ring]
      ring
    _ ≤ _ := mul_le_of_le_one_left (rpow_nonneg hd.1.le _) hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
