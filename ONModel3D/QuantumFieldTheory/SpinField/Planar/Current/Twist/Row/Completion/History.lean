module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Completion.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen.Regular
import ONModel3D.StatisticalMechanics.Susceptibility.Moment.Planar

/-! The future minimum of the tilted susceptibility has a
doubling annulus. A positive test price at those radii suffices
for a superlinear comparison at every radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Completion

open NonGaussian (betaChi)
open NonGaussian.Budget (dyadicLog_lower_of_rpow dyadicLog_sub logb_two_pow)
open NonGaussian.Charge (Regular)
open Scaling.Thermal.Length
open Region.Interval (value_ge)
open Region.Suffix (Bound)

variable {l : ℕ} {α θ C p c B : ℝ}

private theorem future (hp : 1 ≤ p) (hp' : p < 4/3) (i : ℕ) :
    ∃ k ≥ i, mass k - p*k ≤ mass i - p*i ∧
      2 * X betaChi (2^k) ≤ X betaChi (2*2^k) := by
  obtain ⟨c,hc,hl⟩ := StatisticalMechanics.Susceptibility.Moment.lower (4/3)
    (by norm_num) (by norm_num)
  obtain ⟨N,hN⟩ := exists_nat_gt (max (i:ℝ)
    ((mass i - p*i - Real.logb 2 c) / (4/3-p)))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hN
  have h₃ := (div_lt_iff₀ (sub_pos.mpr hp')).mp h₂
  have h₄ : 4/3*(N:ℝ) - (-Real.logb 2 c) ≤ mass N :=
    dyadicLog_lower_of_rpow hc (fun n hn => hl n hn) N
  have h₅ : mass i - p*i < mass N - p*N := by linarith only [h₃,h₄]
  have hi : i ≤ N := (Nat.cast_lt.mp h₁).le
  obtain ⟨k,hk,hmin⟩ := (Finset.Icc i N).exists_min_image (fun j => mass j - p*j)
    ⟨i,Finset.mem_Icc.mpr ⟨le_rfl,hi⟩⟩
  obtain ⟨hik,hkN⟩ := Finset.mem_Icc.mp hk
  have hki := hmin i (Finset.mem_Icc.mpr ⟨le_rfl,hi⟩)
  have hk' : k < N := lt_of_le_of_ne hkN (fun he => by subst k; exact h₅.not_ge hki)
  have ht := hmin (k+1) (Finset.mem_Icc.mpr ⟨by omega,hk'⟩)
  rw [Nat.cast_add,Nat.cast_one] at ht
  have hb : ∀ n, 0 < X betaChi n := positive (in_band critical.property)
  refine ⟨k,hik,hki,?_⟩
  rw [← pow_succ']
  apply (Real.logb_le_logb one_lt_two (mul_pos two_pos (hb _)) (hb _)).mp
  rw [Real.logb_mul two_ne_zero (hb _).ne',Real.logb_self_eq_one (by norm_num)]
  change 1 + mass k ≤ mass (k+1)
  linarith only [ht,hp]

theorem Step.history (h : Step l α θ C) (hl : 4 ≤ l)
    (hα : 0 < α) (hα' : α < 1/12) (hθ : 0 < θ) (hb : Bound l α)
    (hc : 0 < c) (hc' : c ≤ 1)
    (hw : ∀ i : ℕ, 2 * X betaChi (2^i) ≤ X betaChi (2*2^i) → Supported l i c) :
    ∃ D : ℝ, ∀ i j : ℕ, j ≤ i →
      (1+3*α)*((i:ℝ)-j) - D ≤ mass i - mass j := by
  obtain ⟨A,hA⟩ := h.price hl hθ hb
  refine ⟨(C+A-Real.logb 2 c)/θ,fun i j hji => ?_⟩
  obtain ⟨k,hik,hk,hg⟩ := future (p := 1+3*α) (by linarith) (by linarith) i
  have hs := h (hji.trans hik) hc (hc'.trans (value_ge (by omega : 1 ≤ l) k)) (hw k hg)
  have he : (1+3*α)*((k:ℝ)-j) - (mass k - mass j) ≤ (C+A-Real.logb 2 c)/θ := by
    rw [le_div_iff₀ hθ]
    linarith only [hs,hA j]
  linarith only [hk,he]

theorem regular (hp : 0 < p)
    (h : ∀ i j : ℕ, j ≤ i → p*((i:ℝ)-j) - B ≤ mass i - mass j) :
    ∃ A : ℝ, 0 < A ∧ ∀ s : ℕ, 1 ≤ s → Regular (X betaChi) p A s := by
  have hb := in_band critical.property
  have hx : ∀ n, 0 < X betaChi n := positive hb
  let D := max ((2:ℝ)^p) (4*Critical.slidingConstant*(2:ℝ)^B)
  have hd : 0 < D := lt_of_lt_of_le (by positivity : 0 < (2:ℝ)^p) (le_max_left ..)
  have h₀ (i : ℕ) : Regular (X betaChi) p D (2^i) := by
    refine Remote.Screen.regular (β := betaChi) hb hp.le (le_refl 2) ?_
    intro j hj _
    rw [← div_le_iff₀ (hx _),Nat.cast_pow,Nat.cast_pow,Nat.cast_two]
    apply (Real.logb_le_logb one_lt_two (div_pos (hx _) (hx _)) (by positivity)).mp
    rw [← dyadicLog_sub hx,Real.logb_mul (by positivity) (by positivity),
      Real.logb_rpow two_pos (by norm_num),Real.logb_rpow_eq_mul_logb_of_pos (by positivity),
      Real.logb_div (by positivity) (by positivity),logb_two_pow,logb_two_pow]
    change mass j - mass i ≤ _
    linarith only [h i j hj.le]
  have hs₀ := Critical.slidingConstant_pos
  refine ⟨D * 4 * Critical.slidingConstant,by positivity,?_⟩
  intro s hs r hr hrs
  let i := Nat.log 2 s + 1
  have hi : s ≤ 2^i := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) s).le
  have hi' : 2^i ≤ 2*s := by
    unfold i
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  have hu := (mono hb hi').trans (Jump.scale hb hs (by decide : 1 ≤ 2))
  have ht : ((r:ℝ)/↑(2^i:ℕ))^p ≤ ((r:ℝ)/s)^p :=
    Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr hs)
        (Nat.cast_le.mpr hi)) hp.le
  refine (h₀ i r hr (hrs.trans hi)).trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left ht hd.le) hu (hx _).le (by positivity)).trans_eq ?_)
  rw [Nat.cast_two]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Completion
