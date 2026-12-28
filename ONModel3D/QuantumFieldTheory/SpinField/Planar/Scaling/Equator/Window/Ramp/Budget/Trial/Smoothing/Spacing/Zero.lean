module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing.Bounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! First apply the transfer at order zero. This replaces a
pointwise bound by the actual amplitude ratio before taking the
starting cost of the long differences. -/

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

def Base (ν : State) (M : ℝ) : Prop :=
  ∀ {r n : ℕ} {ι : Type} [Fintype ι] {X : ι → Observable},
    1 ≤ r → r ≤ n → Family ν r X →
    (∑ i, prediction (X i) n) ≤ M * (amplitude ν n / amplitude ν r)

private theorem free_start (h : Family ν r X) (hn : 1 ≤ n) :
    (∑ i, prediction (X i) n) ≤ 2 := by
  simpa only [jump,zero_add,pow_one] using h.start 0 0 hn

theorem base (a : Growth ν α C) (ht : Current.BoundedTwist)
    (hm : Mirrors ν k B) (hk : 1 ≤ k) (hb : 1 ≤ B) :
    ∃ M : ℝ, 0 < M ∧ Base ν M := by
  obtain ⟨K,D,A,hK,hD,hA,htr⟩ := transfer a ht hm hk hb 0
  let L := 8*K
  have hc := a.constant_pos
  have hL : 1 ≤ L := by unfold L; omega
  refine ⟨max (2 * (C * ((2*L:ℕ):ℝ)^2)) (D * ((L:ℝ)^3 * (2*C) + A)),
    lt_of_lt_of_le (by positivity) (le_max_right ..),?_⟩
  intro r n ι _ X hr hn hx
  let T := amplitude ν n / amplitude ν r
  have ht' : 0 < T := div_pos (amplitude_pos a.free _) (amplitude_pos a.free _)
  have h₀ := free_start hx (hr.trans hn)
  rcases le_total n (2*L*r) with h|h
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left ..) ht'.le)
    rw [mul_assoc]
    exact h₀.trans (le_mul_of_one_le_right zero_le_two (one_le_ratio a hr hn h))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) ht'.le)
  have h₁ : 2 * (8*(K*r)) ≤ n := by simpa only [L,mul_assoc] using h
  have hz : (0:Site) ∈ box 0 := Stress.Fixed.Construction.Displacement.origin_mem _
  have hx' := htr (s := 0) (u := 0) hr
    (by simpa only [zero_mul,add_zero] using h₁ : 2 * (8*(K*(r+0*0))) ≤ n) hz hx
  simp only [zero_mul,add_zero,zero_add,predictionSum,jump,pow_zero,mul_one] at hx'
  have he : 8*(K*r) = L*r := (Nat.mul_assoc _ _ _).symm
  rw [he] at hx'
  apply le_of_mul_le_mul_left _ (pow_pos (Nat.cast_pos.mpr (hr.trans hn)) 3)
  refine hx'.trans ?_
  have hp := (mul_le_mul_of_nonneg_left (free_start hx (Nat.mul_pos hL hr))
    (show (0:ℝ) ≤ ((L*r:ℕ):ℝ)^3 by positivity))
  rw [Nat.cast_mul,mul_pow] at hp
  have hq := mul_le_mul_of_nonneg_left (transport a hr hn)
    (show (0:ℝ) ≤ (L:ℝ)^3 * 2 by positivity)
  rw [Nat.cast_mul,mul_pow]
  nlinarith only [mul_le_mul_of_nonneg_left hp hD.le,mul_le_mul_of_nonneg_left hq hD.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing
end
