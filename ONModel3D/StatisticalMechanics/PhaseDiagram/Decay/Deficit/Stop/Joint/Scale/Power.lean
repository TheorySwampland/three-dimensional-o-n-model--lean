module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Scale.Opening

/-! Paying the rank prices at both radii, uniformly over the low and scalar thresholds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Balance

open MeasureTheory Finset Ladder Endpoint
open Ladder.Insert (Scale)
open Report (Record)
open Joint (Mark Layout)

variable {A C p δ : ℝ} {L : ℕ}

open Filter
open Joint (radius pairRadius reserve thickness startGain)
open Joint.Control (shrink initialCost)
variable {κ b c : ℝ} {n H : ℕ}

theorem priced (hκ : 0 < κ) (hκ' : κ ≤ δ/10^6) (b : ℝ) (H : ℕ)
    {D : ℝ} (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := atScale κ b δ n H
      D * price (firstOrder κ n) (pairRadius κ n) * r.a ≤ r.y ∧
      D * price (firstOrder κ n) r.y * r.a ≤ r.y ∧
      D * price (firstOrder κ n) r.y * r.a^2 ≤ r.k := by
  have h₁ : 4*κ + -(δ/100) < -(κ/1000) := by linarith
  have h₂ : 4*κ + -(δ/100)*2 < -index κ δ := by unfold index; linarith
  filter_upwards [eventually_ge_atTop 1,prices hκ,power_le D h₁,power_le D h₂] with n hn h h₃ h₄
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have h₅ (v : ℝ) (hv : price (firstOrder κ n) v ≤ (n:ℝ)^(4*κ)) :
      D * price (firstOrder κ n) v * (n:ℝ)^(-(δ/100)) ≤ radius κ n := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hD) (by positivity)).trans ?_
    rwa [mul_assoc,← Real.rpow_add hn']
  refine ⟨h₅ _ h.2,h₅ _ h.1,?_⟩
  dsimp only [atScale]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.1 hD) (by positivity)).trans ?_
  rw [mul_assoc,← Real.rpow_mul_natCast hn'.le,← Real.rpow_add hn']
  push_cast
  exact h₄

theorem price_energy (hκ : 0 < κ) (hb : 0 < b) (δ : ℝ) (H : ℕ)
    {D : ℝ} (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := atScale κ b δ n H
      price (firstOrder κ n) (pairRadius κ n) * r.E ≤ r.a ∧
      D * price (firstOrder κ n) r.y * r.E ≤ r.x := by
  filter_upwards [prices hκ,shift_le hκ hb 1 (4*κ) (-(δ/100)),
    shift_le hκ hb D (4*κ) (-((H:ℝ)+1))] with n hn he he'
  rw [one_mul] at he
  exact ⟨(mul_le_mul_of_nonneg_right hn.2 (Real.sqrt_nonneg _)).trans he,
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn.1 hD) (Real.sqrt_nonneg _)).trans he'⟩

theorem price_extra (hκ : 0 < κ) (hb : 0 < b) (δ C : ℝ) (H : ℕ) :
    ∀ᶠ n : ℕ in atTop, let r := atScale κ b δ n H
      12*r.E*C ≤ r.x ∧ 48*C^2*r.E ≤ r.y^3*r.k*r.ω := by
  filter_upwards [eventually_ge_atTop 1,shift_le hκ hb (12*C) 0 (-((H:ℝ)+1)),
    shift_le hκ hb (48*C^2) 0 (-(κ/1000)*3 + -index κ δ + -(H:ℝ))] with n hn h₁ h₂
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  simp only [Real.rpow_zero,mul_one] at h₁ h₂
  dsimp only [atScale,Joint.radius]
  rw [mul_right_comm (12:ℝ),← Real.rpow_mul_natCast hn'.le,← Real.rpow_add hn',← Real.rpow_add hn']
  push_cast
  exact ⟨h₁,h₂⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Balance
end
