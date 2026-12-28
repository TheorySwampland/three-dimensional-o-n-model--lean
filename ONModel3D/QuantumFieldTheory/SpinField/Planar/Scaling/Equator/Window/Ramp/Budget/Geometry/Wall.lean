module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Geometry.Border
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Dyadic grid walls at one positive level. The lost volume is
estimated before retaining any of the candidate centers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Geometry

open Finset StatisticalMechanics

def period (r : ℕ) (N x : ℝ) := r * 2 ^ Nat.log 2 ⌊N^x⌋₊

def exclusion (r : ℕ) (N σ x : ℝ) := ⌈3 * ((r:ℝ) * N^(x-σ))⌉₊

variable {r R : ℕ} {N σ x y : ℝ} {U : Finset Site} {c : Site}

theorem period_pos (hr : 0 < r) (N x : ℝ) : 0 < period r N x :=
  Nat.mul_pos hr (by positivity)

theorem period_bounds (r : ℕ) (hn : 1 ≤ N) (hx : 0 ≤ x) :
    (r:ℝ) * N^x ≤ 2 * period r N x ∧ (period r N x : ℝ) ≤ (r:ℝ) * N^x := by
  have ha := Real.one_le_rpow hn hx
  have hu := Nat.floor_le (zero_le_one.trans ha)
  have hl := Nat.lt_of_floor_lt (a := N^x)
    (Nat.lt_pow_succ_log_self (show 1 < (2:ℕ) by decide) ⌊N^x⌋₊)
  have he := Nat.pow_log_le_self 2 (Nat.floor_pos.mpr ha).ne'
  rw [pow_succ',Nat.cast_mul,Nat.cast_two] at hl
  rw [period,Nat.cast_mul,mul_left_comm 2]
  exact ⟨mul_le_mul_of_nonneg_left hl.le (Nat.cast_nonneg _),
    mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr he).trans hu) (Nat.cast_nonneg _)⟩

theorem period_dvd (r : ℕ) (hn : 1 ≤ N) (hxy : x ≤ y) :
    period r N x ∣ period r N y :=
  mul_dvd_mul_left _ (pow_dvd_pow _ (Nat.log_mono_right (Nat.floor_mono
    (Real.rpow_le_rpow_of_exponent_le hn hxy))))

theorem exclusion_bounds (hr : 0 < r) (hn : 1 ≤ N) (hx : σ ≤ x) :
    (r:ℝ) + 2 * ((r:ℝ) * N^(x-σ)) ≤ exclusion r N σ x ∧
      (exclusion r N σ x : ℝ) ≤ 4 * ((r:ℝ) * N^(x-σ)) := by
  have h₁ := le_mul_of_one_le_right (Nat.cast_nonneg r)
    (Real.one_le_rpow hn (sub_nonneg.mpr hx))
  have h₂ : 1 ≤ (r:ℝ) := Nat.one_le_cast.mpr hr
  unfold exclusion
  refine ⟨le_trans ?_ (Nat.le_ceil _), (Nat.ceil_lt_add_one ?_).le.trans ?_⟩ <;>
    linarith only [h₁,h₂]

theorem wall_bound (hr : 0 < r) (hn : 1 ≤ N) (hR : (r:ℝ) * N ≤ R)
    (hs : 0 ≤ σ) (hx : σ ≤ x) (hx' : x ≤ 1)
    (hu : U ⊆ move c (box (2*R))) :
    ((strip U (period r N x) (exclusion r N σ x)).card : ℝ) ≤
      16464 * R^3 * N^(-σ) := by
  have hp := zero_lt_one.trans_le hn
  obtain ⟨hl,ht⟩ := period_bounds r hn (hs.trans hx)
  have hl' := period_pos hr N x
  have ht' : period r N x ≤ R := Nat.cast_le.mp
    (ht.trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_self_of_one_le hn hx') (Nat.cast_nonneg _)).trans hR))
  let t := period r N x
  let w := exclusion r N σ x
  have hw : (w:ℝ) ≤ 8 * t * N^(-σ) := by
    refine (exclusion_bounds hr hn hx).2.trans ?_
    rw [sub_eq_add_neg,Real.rpow_add hp,← mul_assoc (r:ℝ),← mul_assoc 4]
    exact mul_le_mul_of_nonneg_right (by unfold t; linarith only [hl]) (by positivity)
  apply (mul_le_mul_iff_left₀ (Nat.cast_pos.mpr hl' : 0 < (t:ℝ))).mp
  calc
    _ ≤ (2058:ℝ) * w * R^3 := by exact_mod_cast strip_card hl' ht' hu w
    _ ≤ 2058 * (8*t*N^(-σ)) * R^3 := by gcongr
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Geometry
end
