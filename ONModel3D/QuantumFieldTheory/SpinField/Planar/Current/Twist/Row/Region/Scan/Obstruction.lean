module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Scan.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Removal

/-! A price peak of growing age after a regular scale cannot
persist when the retained mass estimate holds at all but a
sparse set of ordinary records. The margin and the number of
initial factors discarded are fixed before choosing the interval. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Scan

open Filter NonGaussian Budget StatisticalMechanics.PhaseDiagram
open Critical (slidingConstant)
open Scaling.Thermal.Length (X)
open Region.Interval (value)
open Charge (Regular)

local notation "χ" => dyadicLog (X betaChi)
local notation "ν" => XY.freeState betaChi

variable {δ η C a α τ K θ : ℝ} {l k₀ J : ℕ} {W : ℕ → Prop}

theorem impossible (S : Run l δ η C) (hl : 4 ≤ l) (hC : 1 ≤ C) (hη : δ ≤ η)
    (ha : 0 < a) (ha' : a ≤ 1) (hα : 0 < α) (hαδ : α < δ)
    (hτ : 0 ≤ τ) (hτα : τ < α) (hτ' : τ ≤ 1)
    (hr : Rare S a {v | IsRecord χ (1+α) v ∧ ¬W v}) (hK : 2 ≤ K)
    (hk₀ : 0 < k₀) (hθ : 0 < θ) (hsm : θ + 1/(k₀:ℝ)^2 ≤ 1/10000)
    (he : ∃ᶠ k : ℕ in atTop, Retain.Estimate W α τ K θ k₀ k J) : False := by
  let ε := (δ-α)/2
  have hε : 0 < ε := half_pos (sub_pos.mpr hαδ)
  have h₀ : 0 < δ-(α+ε) := by unfold ε; linarith only [hαδ]
  obtain ⟨c,hc,d,hstart⟩ := Interval.start hl hα hαδ hη hC ha ha'
  obtain ⟨ζ,hζ,hsel⟩ := Interval.select hα hτ hτα (12*θ/Real.log 2) hc hε
  obtain ⟨k,hE,hk,hs⟩ := (he.and_eventually ((eventually_gt_atTop 0).and hsel)).exists
  obtain ⟨I,g,hg,htrans⟩ := Removal.intervals_of_price hl hK hk₀ hk hτ' hθ hsm hE
  obtain ⟨q,hq⟩ := pow_unbounded_of_one_lt (12644352*(4*slidingConstant)) one_lt_two
  have hn := S.long ha
  have h₁ := (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop).comp hn
  have h₂ := h₁.const_mul_atTop hc
  have h₃ := h₂.const_mul_atTop h₀
  obtain ⟨r,hd,hp,hP,h₂',h₃'⟩ := ((S.grows.eventually_ge_atTop d).and
    ((hn.eventually (hs k₀ J I g hg)).and ((hr ζ hζ).and
      ((h₂.eventually_ge_atTop g).and (h₃.eventually_ge_atTop q))))).exists
  have hrec := S.record r
  obtain ⟨m,_,hm,hm',hc',hrecord,hlo⟩ :=
    hstart _ _ (by have := hrec.le; omega) (S.initial r) hrec
  have hmg : m+g ≤ S.last r := by
    have : g ≤ S.last r-m := Nat.cast_le.mp (h₂'.trans hc')
    omega
  obtain ⟨L,hL,hgood,hcost⟩ := hp m _ hm hm' hc' hrecord W hP
  have hu := htrans (2^S.last r) (one_le_pow₀ one_le_two) hrec.high
  rw [Nat.log_pow (by decide : 1 < 2)] at hu
  obtain ⟨U,hU,hpaid⟩ := hu m hmg L hL hgood
  have ht := Row.Segment.comparison (one_le_pow₀ one_le_two)
    (Nat.log_pow (by decide : 1 < 2) (S.last r)).symm hL (fun b hb => (hgood b hb).1)
    hcost (by norm_num : (0:ℝ) ≤ 12644352) hU hpaid
  apply hq.not_ge
  rw [← Real.rpow_natCast]
  rw [Nat.cast_sub hm'] at hc'
  refine (Real.rpow_le_rpow_of_exponent_le one_le_two
    (h₃'.trans (mul_le_mul_of_nonneg_left hc' h₀.le))).trans ?_
  rw [sub_mul,Real.rpow_sub two_pos,div_le_iff₀ (by positivity)]
  rw [← Real.rpow_natCast_mul two_pos.le,Nat.cast_sub hm',mul_comm _ δ] at hlo
  exact hlo.trans ht

theorem power_of_estimate (hl : 4 ≤ l) (hδ : 0 < δ) (hη : δ ≤ η) (hC : 1 ≤ C)
    (he : ∀ {α τ : ℝ} {W : ℕ → Prop}, Retain.Record.Prepared ν α W →
      0 < α → α < 1/8 → 0 < τ → τ < 1 →
      ∀ᶠ K : ℝ in atTop, ∀ᶠ k₀ : ℕ in atTop, ∃ (θ : ℝ) (J : ℕ),
      0 < θ ∧ θ + 1/(k₀:ℝ)^2 ≤ 1/1000000 ∧
        ∀ᶠ k : ℕ in atTop, Retain.Estimate W α τ K θ k₀ k J) :
    ∃ A ≥ (1:ℝ), ∀ i n : ℕ, i ≤ n → Regular (X betaChi) (1+η) C (2^i) →
      value l n ≤ A * ((2:ℝ)^(n-i))^δ * value l i := by
  by_contra hf
  obtain ⟨S⟩ := run (by omega) hδ.le hf
  let α := min (δ/2) (1/16)
  have hα : 0 < α := lt_min (half_pos hδ) (by norm_num)
  have hα' : α < 1/8 := lt_of_le_of_lt (min_le_right ..) (by norm_num)
  have hαδ : α < δ := lt_of_le_of_lt (min_le_left ..) (half_lt_self hδ)
  have ha : 0 < α/12 := by positivity
  have ha' : α/12 ≤ 1 := by linarith only [hα']
  obtain ⟨W,hW,hr⟩ := prepare S hl hδ hη hC ha ha' (by linarith only [hαδ]) hα hα'
  have hτ := half_pos hα
  have hτ' : α/2 < 1 := by linarith only [hα']
  obtain ⟨K,hK,h⟩ := ((eventually_ge_atTop 2).and (he hW hα hα' hτ hτ')).exists
  obtain ⟨k₀,hk₀,θ,J,hθ,hsm,he'⟩ := ((eventually_gt_atTop 0).and h).exists
  exact impossible S hl hC hη ha ha' hα hαδ hτ.le (half_lt_self hα) hτ'.le
    hr hK hk₀ hθ (hsm.trans (by norm_num)) he'.frequently

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Scan
