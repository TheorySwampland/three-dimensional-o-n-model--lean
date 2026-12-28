module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing.Transfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The long-step prediction estimate with its actual support
radius in the numerator. A fixed change of the reference radius
costs at most its squared ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Qualification (amplitude amplitude_pos)
open Stress.Fixed
open Stress.Fixed.Shell (mirror mirror_nonneg)
open Plan.Scale (State Growth)

variable {ν : State} {r s b n k h l : ℕ} {B C α : ℝ} {u : Site}
    {ι : Type} [Fintype ι] {X : ι → Observable}

def Bounds (ν : State) (b : ℕ) (A : ℝ) : Prop :=
  ∀ {r n s : ℕ} {u : Site} {ι : Type} [Fintype ι] {X : ι → Observable},
    1 ≤ r → 2 ≤ n → r+b*s ≤ n → u ∈ box s → Family ν r X →
      predictionSum X u b (8*n) ≤
        A * (((r+b*s:ℕ):ℝ) / ((8*n:ℕ):ℝ))^b * (amplitude ν (8*n) / amplitude ν r)

theorem compare_radius (a : Growth ν α C) (hr : 1 ≤ r) (hn : r ≤ n) (hl : n ≤ k*r) :
    amplitude ν r ≤ C * (k:ℝ)^2 * amplitude ν n := by
  have hu : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hc := a.constant_pos
  have hv := amplitude_pos a.free n
  have hh : (n:ℝ)^2 ≤ ((k:ℝ)*r)^2 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast hl) _
  apply le_of_mul_le_mul_left _ (pow_pos hu 2)
  refine (quadratic a hr hn).trans ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hc.le) hv.le).trans_eq
    (by ring)

theorem compare_ratio (a : Growth ν α C) (hr : 1 ≤ r) (hn : r ≤ n)
    (hl : n ≤ k*r) (j : ℕ) :
    amplitude ν r / amplitude ν j ≤
      C * (k:ℝ)^2 * (amplitude ν n / amplitude ν j) := by
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (compare_radius a hr hn hl) (amplitude_pos a.free _).le

theorem one_le_ratio (a : Growth ν α C) (hr : 1 ≤ r) (hn : r ≤ n)
    (hl : n ≤ k*r) :
    1 ≤ C * (k:ℝ)^2 * (amplitude ν n / amplitude ν r) := by
  simpa only [div_self (amplitude_pos a.free r).ne'] using compare_ratio a hr hn hl r

theorem absorb_length {q : ℝ} (hq : 0 ≤ q) (hn : 1 ≤ n)
    (hl : n ≤ k*r) (b : ℕ) :
    q ≤ (q * (k:ℝ)^b) * ((r:ℝ)/n)^b := by
  have ha : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have ht : (n:ℝ) ≤ (k:ℝ)*r := by exact_mod_cast hl
  rw [mul_assoc,← mul_pow,← mul_div_assoc]
  exact le_mul_of_one_le_right hq (one_le_pow₀ ((one_le_div ha).mpr ht))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing
end
