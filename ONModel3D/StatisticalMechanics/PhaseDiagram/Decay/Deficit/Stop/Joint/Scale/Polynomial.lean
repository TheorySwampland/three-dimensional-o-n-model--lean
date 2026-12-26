module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Scale.Stable

/-! Power comparisons for the observation accuracy. These estimates precede the choice of the record. -/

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

/-- The price of a localized mark on the scalar column. -/
def index (κ δ : ℝ) := 3*(δ/100)/2 + κ/5000

/-- The prices at `n`. These do not depend on the number of reports, the volume or the
observation strength. -/
def atScale (κ b δ : ℝ) (n H : ℕ) : Rate where
  y := radius κ n
  a := (n:ℝ)^(-(δ/100))
  t := (n:ℝ)^(-(5*(δ/100)/4))
  u := (n:ℝ)^(-(3*(δ/100)/2))
  k := (n:ℝ)^(-index κ δ)
  ω := (n:ℝ)^(-(H:ℝ))
  x := (n:ℝ)^(-((H:ℝ)+1))
  ε := shrink κ n
  E := √(2*reserve κ b n)

theorem power_le (C : ℝ) {x y : ℝ} (h : x < y) :
    ∀ᶠ n : ℕ in atTop, C*(n:ℝ)^x ≤ (n:ℝ)^y := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr h)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,ht.eventually_ge_atTop C] with n hn hc
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  change C ≤ (n:ℝ)^(y-x) at hc
  exact (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hn'.le x)).trans_eq (by
    rw [← Real.rpow_add hn',sub_add_cancel])

theorem shift_le (hκ : 0 < κ) (hb : 0 < b) (C x y : ℝ) :
    ∀ᶠ n : ℕ in atTop, C*(n:ℝ)^x * √(2*reserve κ b n) ≤ (n:ℝ)^y := by
  have ht := (((Joint.reserve_small hκ hb (2*(x-y))).const_mul 2).sqrt).const_mul C
  rw [mul_zero,Real.sqrt_zero,mul_zero] at ht
  filter_upwards [eventually_ge_atTop 1,ht.eventually_le_const zero_lt_one] with n hn hc
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  change C * √(2*((n:ℝ)^(2*(x-y))*reserve κ b n)) ≤ 1 at hc
  rw [mul_left_comm,Real.sqrt_mul (by positivity),mul_comm 2 (x-y),
    Real.rpow_mul hn'.le,Real.rpow_two,Real.sqrt_sq (by positivity),Real.rpow_sub hn'] at hc
  rw [← div_le_one (by positivity : 0 < (n:ℝ)^y)]
  exact le_trans (le_of_eq (by ring)) hc

theorem cutoff (hκ : 0 < κ) (hn : 1 ≤ n) :
    (((16*firstOrder κ n : ℕ):ℝ)) ≤ 32*(n:ℝ)^κ := by
  have h₁ : 1 ≤ (n:ℝ)^κ := Real.one_le_rpow (by exact_mod_cast hn) hκ.le
  have h₂ : (firstOrder κ n:ℝ) < (n:ℝ)^κ + 1 := Nat.ceil_lt_add_one (by positivity)
  push_cast
  linarith

theorem prices (hκ : 0 < κ) : ∀ᶠ n : ℕ in atTop,
    price (firstOrder κ n) (radius κ n) ≤ (n:ℝ)^(4*κ) ∧
    price (firstOrder κ n) (pairRadius κ n) ≤ (n:ℝ)^(4*κ) := by
  filter_upwards [eventually_ge_atTop 1,power_le (4^6*32^3)
    (by linarith : κ/1000*6 + κ*3 < 4*κ)] with n hn hc
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have h₀ : price (firstOrder κ n) (radius κ n) ≤ price (firstOrder κ n) (pairRadius κ n) := by
    have h₁ := Joint.pair_pos κ hn
    have h₂ : pairRadius κ n ≤ radius κ n := by unfold pairRadius; linarith [Joint.radius_pos κ hn]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity)
      (pow_le_pow_left₀ h₁.le h₂ 6)) (by positivity)
  suffices h : price (firstOrder κ n) (pairRadius κ n) ≤ (n:ℝ)^(4*κ) from ⟨h₀.trans h,h⟩
  unfold price
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (cutoff hκ hn) 3)
    (by unfold pairRadius radius; positivity)).trans (le_trans (le_of_eq ?_) hc)
  rw [pairRadius,radius,Real.rpow_neg hn'.le,← inv_pow,inv_div,div_inv_eq_mul,
    mul_pow,mul_pow,← Real.rpow_mul_natCast hn'.le,← Real.rpow_mul_natCast hn'.le,
    Real.rpow_add hn']
  push_cast
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Balance
end
