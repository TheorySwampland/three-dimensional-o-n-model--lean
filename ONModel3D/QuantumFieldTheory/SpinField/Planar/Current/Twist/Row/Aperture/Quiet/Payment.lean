module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Quiet.Payment.Support
import Mathlib.Tactic.Linarith

/-! Charge a whole list of long intervals against a fixed supported
price at the right endpoint. The first few retained costs are
discarded. The endpoint loss depends only on the two price bounds,
even if the larger scale has least eventual price one. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Quiet

open Filter NonGaussian Budget StatisticalMechanics PhaseDiagram
open NonGaussian.Threshold (betaChi_pos free_at_chi)
open Scaling.Thermal.Length
open Region (position place)
open Critical (slidingConstant)
open Completion (Supported)

variable {l i j k₀ k J I : ℕ} {α τ K θ B C : ℝ} {L : List Budget.Segment}
local notation "χ" => dyadicLog (X betaChi)
local notation "ν" => XY.freeState betaChi

private theorem account {N : ℕ} (hB : 0 < B) (hC : 0 < C)
    (hL : Admissible χ α k₀ k J N L) (hlong : ∀ b ∈ L, b.long = true)
    (h : B / C ≤ (343 * 64 * 12 * (2*6)) * Height.Wave.U θ k₀ L *
      ((2:ℝ)^i/2^j) * (X betaChi (2^j) / X betaChi (2^i)) *
      ((L.drop I).map (Long.cost ν τ k)).prod) :
    -(Real.logb 2 (343 * 64 * 12 * (2*6) : ℝ) - Real.logb 2 (B / C)) ≤
      χ j - χ i - ((j:ℝ)-i) + (12*θ/Real.log 2)*L.length -
        totalCost χ 0 τ (L.drop I) := by
  have hprod : ((L.drop I).map (Long.cost ν τ k)).prod =
      (2 : ℝ)^(-totalCost χ 0 τ (L.drop I)) :=
    Row.Segment.product free_at_chi (hL.sublist (List.drop_sublist I L))
      (fun b hb => hlong b ((List.drop_sublist I L).subset hb)) τ
  rw [hprod,Row.Segment.height θ k₀ hlong] at h
  have hp : ∀ n, 0 < X betaChi n := positive ⟨betaChi_pos,le_rfl⟩
  have hi := hp (2^i)
  have hj := hp (2^j)
  have hu := Real.logb_le_logb_of_le one_lt_two (div_pos hB hC) h
  rw [Real.logb_mul (by positivity) (by positivity),Real.logb_rpow two_pos (by norm_num),
    Real.logb_mul (by positivity) (div_pos hj hi).ne',← dyadicLog_sub hp,
    Real.logb_mul (by positivity) (by positivity),
    Real.logb_div (pow_pos two_pos i).ne' (pow_pos two_pos j).ne',logb_two_pow,logb_two_pow,
    Real.logb_mul (by positivity) (by positivity),Real.logb_rpow two_pos (by norm_num)] at hu
  linarith only [hu]

theorem payment {W : ℕ → Prop} (hl : 4 ≤ l) (hB : 0 < B)
    (hC : ∀ n : ℕ, Region.price l (2^n) ≤ C) (hK : 2 ≤ K)
    (hk₀ : 0 < k₀) (hk : 0 < k) (hτ : τ ≤ 1) (hθ : 0 < θ)
    (hsm : θ + 1/(k₀:ℝ)^2 ≤ 1/10000)
    (he : Retain.Estimate W α τ K θ k₀ k J) :
    ∃ I g : ℕ, 1 ≤ g ∧ ∃ D ≥ (0:ℝ), ∀ i j : ℕ, g ≤ i → i+g ≤ j →
      Supported l j B → ∀ L : List Budget.Segment,
      Admissible χ α k₀ k J (j-g) L →
      (∀ b ∈ L, b.long = true ∧ i+g ≤ b.u ∧ W b.v) →
      -D ≤ χ j - χ i - ((j:ℝ)-i) + (12*θ/Real.log 2)*L.length -
        totalCost χ 0 τ (L.drop I) := by
  obtain ⟨I,R,H,he⟩ := he
  obtain ⟨g,hg,hR,h₀,hH,hd,hfit,hslide⟩ := Removal.margin l R H hθ
  let E := Real.logb 2 (343 * 64 * 12 * (2*6) : ℝ) - Real.logb 2 (B / (C+1))
  refine ⟨I,g,by omega,max 0 E,le_max_left ..,?_⟩
  intro i j _ hij hw L hL hb
  have hs : 2^(i+g) ≤ (2:ℕ)^j := Nat.pow_le_pow_right (by decide) hij
  have hf : (l+5)*2^i ≤ 2^(i+g) := by
    rw [add_comm i g,pow_add]
    exact Nat.mul_le_mul_right _ hfit
  have hs' := ((Nat.mul_le_mul_right _ (by omega : l+2 ≤ l+5)).trans hf).trans hs
  have hx : slidingConstant * (↑(2^i : ℕ) : ℝ) ≤ ↑(2^j : ℕ) := by
    refine (mul_le_mul_of_nonneg_right hslide (Nat.cast_nonneg _)).trans ?_
    rw [Nat.cast_pow,Nat.cast_ofNat,← pow_add,add_comm]
    exact_mod_cast hs
  have hu (b) (h : b ∈ L) := (hb b h).2.1
  have hlong (b) (h : b ∈ L) := (hb b h).1
  have hbox : 2^j ≤ (2:ℕ)^j := le_rfl
  have ht := Surface.Layout.of_record hL hk₀ hk hθ.le hsm hg h₀ hd hbox hij hu
  have hL' := hL.mono (by omega : j-g ≤ j-(g-2))
  have hroom := Surface.Layout.room (by omega : g ≤ j) hbox hH
  have hstep := he ht hL' (fun b h =>
    ⟨hlong b h,(hb b h).2.2,by
      have := hu b h
      have := (hL.valid b h).lt hk₀ hk
      omega⟩) hroom
  have hc := lt_add_of_le_of_pos (hC i) zero_lt_one
  have hc' := (zero_lt_one.trans_le (Region.price_ge (by omega : 1 ≤ l) (2^i))).trans hc
  have h := retained hl (one_le_pow₀ one_le_two) hs' hx hB hc hw hf hu hL' ht hK hτ hstep
  refine (neg_le_neg (le_max_right (0:ℝ) E)).trans (account hB hc' hL hlong ?_)
  simpa only [Nat.cast_pow,Nat.cast_two] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Quiet
