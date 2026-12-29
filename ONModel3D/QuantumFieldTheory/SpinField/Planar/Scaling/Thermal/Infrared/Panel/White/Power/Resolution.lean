module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Resolution
import Mathlib.Tactic.Linarith

/-! # A mesh under a fixed physical cutoff

The row hypothesis is only used up to R. The embedded real profile
and stopping rule use the original mesh and the same tolerance.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power

open Equator.Window.Ramp.Budget.Plan
open Equator.Window.Ramp.Budget.Plan.Scale
open Filter

/-- A lattice annulus with a finite-temperature growth certificate. -/
structure Resolution (ν : State) (α C N h : ℝ) (r R : ℕ) : Prop where
  growth : Row ν α C R
  inner : 1 ≤ r
  large : 1 < N
  width : 0 < h
  fine : h ≤ epsilon α
  room : 4*C ≤ N^(sigma α h / 100)
  cap : radius r N 1 ≤ R

variable {ν : State} {α C N h u v : ℝ} {r R : ℕ}

theorem eventual_resolution (hh : 0 < h) (hf : h ≤ epsilon α) (ha : 0 < α) (C : ℝ) :
    ∀ᶠ N : ℝ in atTop, ∀ R r : ℕ, ∀ ν : State, Row ν α C R → 1 ≤ r → (R:ℝ)/r = N →
      Resolution ν α C N h r R := by
  have ht : 0 < sigma α h / 100 := div_pos (sigma_pos ha hh) (by norm_num)
  filter_upwards [eventually_gt_atTop 1, (tendsto_rpow_atTop ht).eventually_ge_atTop (4*C)]
    with N hn hc R r ν hrw hr hR
  refine ⟨hrw,hr,hn,hh,hf,hc,?_⟩
  rw [← hR, radius_one hr]

namespace Resolution

variable (t : Resolution ν α C N h r R)
include t

theorem pos : 0 < N := zero_lt_one.trans t.large

theorem reserve : 0 < sigma α h := sigma_pos t.growth.pos t.width

theorem narrow : 100 * sigma α h < h := by
  rw [sigma_eq]
  exact mul_lt_of_lt_one_left t.width (by
    linarith only [epsilon_le t.growth.pos t.growth.small,t.growth.small])

theorem separate : sigma α h < (1-zeta α)*h := by
  rw [sub_mul,one_mul,← sigma]
  linarith only [t.narrow,t.reserve]

theorem tolerance : Real.logb N (4*C) ≤ sigma α h / 100 :=
  (Real.logb_le_iff_le_rpow t.large (mul_pos (by norm_num) t.growth.constant_pos)).mpr t.room

theorem profile : Scale.Profile α h (Q ν r N) (D ν r N) := by
  have ha := mul_le_mul_of_nonneg_right (epsilon_le t.growth.pos t.growth.small) t.width.le
  have h₀ : sigma α h / 100 ≤ slack α h := by
    unfold slack
    linarith only [ha,sigma_eq α h,t.reserve]
  exact t.growth.calibrate t.inner t.large t.cap t.width t.fine
    (t.room.trans (Real.rpow_le_rpow_of_exponent_le t.large.le h₀))

theorem increment (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    Increment α (sigma α h / 100) (Q ν r N) (D ν r N) u v := by
  have b := t.growth.increment t.inner t.large t.cap hu huv hv
  exact ⟨(sub_le_sub_left t.tolerance _).trans b.magnetic,
    (sub_le_sub_left t.tolerance _).trans b.relative,
    b.harmonic.trans (add_le_add le_rfl t.tolerance)⟩

theorem two : 2 ≤ N^(sigma α h) := by
  exact (show 2 ≤ 4*C by linarith only [t.growth.constant]).trans
    (t.room.trans (Real.rpow_le_rpow_of_exponent_le t.large.le
      (by linarith only [t.reserve])))

theorem strict (hu : 0 ≤ u) (huv : u + sigma α h ≤ v) :
    radius r N u < radius r N v := by
  have hr : 0 < (r:ℝ) := Nat.cast_pos.mpr t.inner
  have hn := t.pos
  have he := Real.rpow_le_rpow_of_exponent_le t.large.le huv
  rw [Real.rpow_add hn] at he
  have h₁ := (mul_le_mul_of_nonneg_left t.two (Real.rpow_nonneg hn.le u)).trans he
  have h₂ := (radius_bound t.inner t.large.le ((add_nonneg hu t.reserve.le).trans huv)).1
  apply Nat.cast_lt (α := ℝ) |>.mp
  refine (radius_bound t.inner t.large.le hu).2.trans_lt ?_
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ hr.le]

end Resolution

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power
end
