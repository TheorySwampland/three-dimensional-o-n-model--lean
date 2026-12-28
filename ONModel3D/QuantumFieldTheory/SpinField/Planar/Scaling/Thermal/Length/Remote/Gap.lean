module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.PairLabel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Violation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Delay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Price

/-! In a failed volume an entire interval of smaller windows must
miss the two-label estimate. The failures share a single finite
graph size and a common bound for all earlier prices. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

open Filter Critical StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open NonGaussian (betaChi)
open Weak (Peak level)
open Weak.Choose (width)
open Weak.Lower (portion portion_pos)

variable {c ξ H : ℝ} {l L B D M : ℕ}

theorem gaps (hn : ¬ ∃ K R : ℝ, 0 < K ∧ 0 ≤ R ∧ Peaks K R l)
    (hc : 0 < c) (hξ : 0 < ξ) (hH : 0 < H)
    (hu : ξ * (127:ℝ)^3 ≤ portion B/8) (hcov : Cover D) (hD : 1 ≤ D) (hl : D+3 ≤ l)
    (hL : 6 ≤ L) (hl' : l < L) (a : Scale L B M)
    (he : ∀ β : Band, ∀ t : ℕ, 1 ≤ t →
      12 * axial (XY.freeState β) (L*t) ≤ c/2 * level β t ^ 2)
    (hy : ∀ β ∈ Set.Ioc 0 betaChi, ∀ i : ℕ, Peak β i → ∀ t : ℕ, 1 ≤ t → M*t ≤ 2^i →
      2 * ((L:ℝ)+3)^2 * slidingConstant * X β t ≤ portion B/8 * X β (2^i)) :
    ∃ C ≥ (1:ℝ), ∃ n : ℕ, ∀ T ≥ (0:ℝ), ∃ K ≥ T, ∃ (β : Band) (i : ℕ),
      T < Weak.quotient β (2^i) ∧ Violation β K C l i ∧
      ∃ᶠ N in atTop, ¬ Uniform (in_band β.property).1.le K N l (2^i) ∧
        (∀ j < i, Uniform (in_band β.property).1.le (C*K) N l (2^j)) ∧
        ∀ j, j+n ≤ i → 2 / Weak.Lower.allowance (portion B) * ((2:ℝ)^(i-j))^6 ≤ K →
          Inner β c (2^j) → ¬ PairLabel β ξ H N (2^i) (2^j) l L B := by
  obtain ⟨C,hC,hv⟩ := violations (by omega : 4 ≤ l) hn
  let U := Current.Twist.Row.Jump.discount (portion B) (factor c) ξ H L
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/6)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  obtain ⟨n,hn₀,hn₁,hc'⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (((tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<2)).eventually_ge_atTop
      (max M (width L))).and (ht.eventually_ge_atTop (U*C)))).exists
  refine ⟨C,hC,n,fun T hT => ?_⟩
  obtain ⟨K,hK,β,i,hq,h⟩ := hv T hT
  refine ⟨K,hK,β,i,hq,h,h.frequent.mono ?_⟩
  rintro N ⟨hF,hprev⟩
  refine ⟨hF,hprev,fun j hj hprice hinner hlabel => hF ?_⟩
  have hK' := hT.trans hK
  have ht' : 1 ≤ 2^j := one_le_pow₀ one_le_two
  have hs : 2^n * 2^j ≤ (2:ℕ)^i := by
    rw [mul_comm,← pow_add]
    exact Nat.pow_le_pow_right (by decide) hj
  have hm := (Nat.mul_le_mul_right (2^j) ((le_max_left ..).trans hn₁)).trans hs
  have hw := (Nat.mul_le_mul_right (2^j) ((le_max_right ..).trans hn₁)).trans hs
  refine ((hprev j (by omega)).jump a hcov hD hl hL hl' ht' hm hw h.peak hinner hc
    (he β _ ht') hH (mul_nonneg (zero_le_one.trans hC) hK') hξ hu
    (hy β (in_band β.property) i h.peak _ ht' hm) hlabel).mono ?_
  have hdiv : (2:ℝ)^i / (2:ℝ)^j = (2:ℝ)^(i-j) := by
    rw [div_eq_iff (by positivity),← pow_add,Nat.sub_add_cancel (by omega)]
  rw [Current.Twist.Row.Jump.ceiling,max_le_iff]
  simp only [Nat.cast_pow,Nat.cast_two,hdiv]
  refine ⟨hprice,?_⟩
  have hmin : (2:ℝ)^n ≤ (2:ℝ)^(i-j) := pow_le_pow_right₀ one_le_two (by omega)
  have hd : U*C ≤ ((2:ℝ)^(i-j))^(1/6:ℝ) :=
    le_trans hc' (Real.rpow_le_rpow (by positivity) hmin (by positivity))
  rw [Real.rpow_neg (by positivity)]
  unfold U at hd
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_left hK'
    ((div_le_one (by positivity : 0 < ((2:ℝ)^(i-j))^(1/6:ℝ))).mpr hd))
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote
