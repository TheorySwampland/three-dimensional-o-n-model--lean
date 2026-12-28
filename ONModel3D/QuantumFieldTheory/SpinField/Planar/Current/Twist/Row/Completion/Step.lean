module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Completion.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Completion.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Suffix.Definition

/-! Each successful block saves a fixed logarithmic amount. Charging
a small multiple of the counting inequality against this saving
gives a strictly superlinear comparison slope. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Completion

open Scaling.Thermal.Length
open Remote.Screen (Settings Sequence reserve capacity rate exponent)
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Budget (Segment dyadicLog dyadicLog_mono dyadicLog_sub logb_two_pow)
open Region.Interval (value value_ge value_le)
open Region.Suffix (logPrice)
open Displace (discount discount_pos)

def mass := dyadicLog (X betaChi)

/-- The right endpoint may be any actual positive test price below
the least eventual price, even when the latter equals one. -/
def Step (l : ℕ) (α θ C : ℝ) : Prop :=
  ∀ ⦃j i : ℕ⦄, j ≤ i → ∀ ⦃K : ℝ⦄, 0 < K → K ≤ value l i → Supported l i K →
    Real.logb 2 K - logPrice l j ≤
      C + θ * (mass i - mass j - (1+3*α)*((i:ℝ)-j))

def cost := Real.logb 2 (343 * 64 * 12 * (2 * 6) : ℝ) + Real.logb 2 2

variable {l i j : ℕ} {K ε : ℝ} {J : List Segment}

private theorem debit (hl : 4 ≤ l) (a : Settings l) (hij : j+a.r+a.r ≤ i)
    (hs : Critical.slidingConstant * (2:ℝ)^j ≤ 2^i)
    (hJ : Sequence critical a.w a.m a.k (j+a.r) (i-a.r) J)
    (hK : 0 < K) (hw : Supported l i K) :
    Real.logb 2 K - logPrice l j ≤ cost + (mass i - mass j) - ((i:ℝ)-j) -
      ((capacity a.k:ℝ)+1) * exponent a.M a.k * J.length := by
  have h := payment hl a hij hs hJ hK hw
  rw [Surface.factor,hJ.factor] at h
  have hm : ∀ n, 0 < X betaChi n := positive (in_band critical.property)
  have hv : 0 < Region.price l (2^j) := zero_lt_one.trans_le (value_ge (by omega : 1 ≤ l) j)
  have hd := discount_pos
  have hi := hm (2^i)
  have hj := hm (2^j)
  have h₀ := Real.logb_le_logb_of_le one_lt_two (div_pos hK (mul_pos two_pos hv)) h
  rw [show 343 * (64 * (12 * Real.exp (Remote.Screen.rate a.M * J.length))) *
      ((2:ℝ)^j/2^i) * (X betaChi (2^i)/X betaChi (2^j)) * (2*6*discount^J.length) =
      (343*64*12*(2*6)) * (Real.exp (Remote.Screen.rate a.M * J.length) * discount^J.length) *
        ((2:ℝ)^j/2^i) * (X betaChi (2^i)/X betaChi (2^j)) by ring,
    Real.logb_div hK.ne' (mul_pos two_pos hv).ne',Real.logb_mul two_ne_zero hv.ne',
    Real.logb_mul (by positivity) (div_pos hi hj).ne',← dyadicLog_sub hm,
    Real.logb_mul (by positivity) (by positivity),
    Real.logb_div (by positivity) (by positivity),logb_two_pow,logb_two_pow,
    Real.logb_mul (by positivity) (by positivity)] at h₀
  have he : Real.logb 2 (Real.exp (Remote.Screen.rate a.M * J.length) * discount^J.length) =
      -(((capacity a.k:ℝ)+1) * exponent a.M a.k * J.length) := by
    have hp := Real.log_pos (one_lt_two : (1:ℝ)<2)
    rw [Real.logb,Real.log_mul (by positivity) (by positivity),Real.log_exp,Real.log_pow,
      exponent]
    field_simp
  rw [he] at h₀
  unfold cost logPrice value mass
  linarith only [h₀]

private theorem long_step (hl : 4 ≤ l) (a : Settings l) (hij : j+a.r+a.r ≤ i)
    (hs : Critical.slidingConstant * (2:ℝ)^j ≤ 2^i)
    (hε : 0 < ε) (he : ε ≤ exponent a.M a.k)
    (hK : 0 < K) (hw : Supported l i K) :
    Real.logb 2 K - logPrice l j ≤ cost + ε * reserve a.k a.r +
      (1-4*ε) * (mass i - mass j - (1+3*(ε/6))*((i:ℝ)-j)) := by
  obtain ⟨J,hJ,hc⟩ := count critical a.positive a.many hij
  change 4 * (mass i - mass j) ≤ _ at hc
  have hd : 0 ≤ (i:ℝ)-j := sub_nonneg.mpr (Nat.cast_le.mpr (by omega))
  have hq : (1-4*ε) * (1+3*(ε/6)) ≤ 1-3*ε := by
    nlinarith only [hε,sq_nonneg ε]
  have h₀ : (capacity a.k:ℝ) * ε ≤ ((capacity a.k:ℝ)+1) * exponent a.M a.k :=
    mul_le_mul (le_add_of_nonneg_right zero_le_one) he hε.le (by positivity)
  linarith only [debit hl a hij hs hJ hK hw,mul_le_mul_of_nonneg_left hc hε.le,
    mul_le_mul_of_nonneg_right hq hd,mul_le_mul_of_nonneg_right h₀ (Nat.cast_nonneg J.length)]

private theorem nearby (hl : 4 ≤ l) (hij : j ≤ i) (hK : 0 < K) (hv : K ≤ value l i)
    {N : ℕ} (hn : i-j ≤ N) (hε : 0 < ε) (hε' : ε ≤ 1/8) :
    Real.logb 2 K - logPrice l j ≤ 9 * (N:ℝ) +
      (1-4*ε) * (mass i - mass j - (1+3*(ε/6))*((i:ℝ)-j)) := by
  have hl' : 1 ≤ l := by omega
  have hj := zero_lt_one.trans_le (value_ge hl' j)
  have hs := Real.logb_le_logb_of_le one_lt_two hK (hv.trans (value_le hl' hij))
  rw [show (128:ℝ) = 2^7 by norm_num,← pow_mul,Real.logb_mul (by positivity) hj.ne',
    logb_two_pow,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hij] at hs
  have hb := in_band critical.property
  have h₀ : mass j ≤ mass i := dyadicLog_mono (positive hb) (fun _ _ h => mono hb h) hij
  have h₁ : 0 ≤ 1 - 4*ε := by linarith only [hε']
  have h₂ : (1-4*ε) * (1+3*(ε/6)) ≤ 2 := by nlinarith only [hε,sq_nonneg ε]
  have hd : 0 ≤ (i:ℝ)-j := sub_nonneg.mpr (Nat.cast_le.mpr hij)
  have hd' : (i:ℝ)-j ≤ N := by rw [← Nat.cast_sub hij]; exact_mod_cast hn
  unfold logPrice
  linarith only [hs,hd',mul_le_mul_of_nonneg_left h₀ h₁,mul_le_mul_of_nonneg_right h₂ hd]

/-- The slope and the constant are fixed before choosing either
radius or any witness on the larger box. -/
theorem step (hl : 4 ≤ l) :
    ∃ α θ C : ℝ, 0 < α ∧ α < 1/12 ∧ 0 < θ ∧ 0 ≤ C ∧ Step l α θ C := by
  obtain ⟨a⟩ := Remote.Screen.settings l
  let ε := min (1/8) (exponent a.M a.k)
  have hε : 0 < ε := lt_min (by norm_num) (a.slow.positive a.k)
  have hε' : ε ≤ 1/8 := min_le_left ..
  let N := a.r + a.r + Nat.ceil Critical.slidingConstant
  refine ⟨ε/6,1-4*ε,max (9*(N:ℝ)) (cost + ε * reserve a.k a.r),
    by positivity,by linarith,by linarith,(show 0 ≤ 9*(N:ℝ) by positivity).trans
      (le_max_left ..),?_⟩
  intro j i hij K hK hv hw
  rcases le_or_gt (i-j) N with hn|hn
  · exact (nearby hl hij hK hv hn hε hε').trans (add_le_add (le_max_left ..) le_rfl)
  have h₀ : j+a.r+a.r ≤ i := by dsimp [N] at hn; omega
  have hs : Critical.slidingConstant ≤ (2:ℝ)^(i-j) := by
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (show Nat.ceil Critical.slidingConstant ≤ 2^(i-j) by
      have h := Nat.lt_two_pow_self (n := i-j)
      dsimp [N] at hn
      omega)
  rw [← Region.Interval.quotient hij,le_div_iff₀ (by positivity)] at hs
  exact (long_step hl a h₀ hs hε (min_le_right ..) hK hw).trans
    (add_le_add (le_max_right ..) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Completion
end
