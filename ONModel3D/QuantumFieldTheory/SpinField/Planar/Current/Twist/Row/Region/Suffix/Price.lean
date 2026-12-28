module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Suffix.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Delay.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Interval.Delay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Series.History

/-! For the loss alternative the expense grows cubically in the
ratio of the two smaller radii. A more distant upper endpoint
absorbs it with a definite logarithmic saving. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Suffix

open Filter NonGaussian NonGaussian.Budget StatisticalMechanics PhaseDiagram
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Qualification (amplitude)
open StatisticalMechanics.PhaseDiagram.Threshold (Side)
open Scaling.Thermal Scaling.Thermal.Length
open Weak (level)
open Weak.Choose (width)
open Weak.Lower (allowance allowance_pos portion portion_pos)
open Jump (discount discount_pos premium premium_pos ceiling)
open Region.Interval (value value_ge quotient)
open Critical (slidingConstant)

variable {α A K c d ξ H : ℝ} {L l B i j k W M : ℕ}

theorem quote_mono {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h : v ≤ max A ((2:ℝ)^(-(M:ℝ)/60)*u)) :
    Real.logb 2 v ≤ max (Real.logb 2 A) (Real.logb 2 u - (M:ℝ)/60) := by
  rcases le_max_iff.mp h with h|h
  · exact (Real.logb_le_logb_of_le one_lt_two hv h).trans (le_max_left ..)
  refine (Real.logb_le_logb_of_le one_lt_two hv h).trans (le_trans (le_of_eq ?_) (le_max_right ..))
  rw [Real.logb_mul (by positivity) hu.ne',Real.logb_rpow two_pos (by norm_num)]
  ring

theorem discount_cube (c d ξ H : ℝ) (L m : ℕ) :
    discount c d ξ (H * ((2:ℝ)^m)^3) L ≤ discount c d ξ H L * ((2:ℝ)^m)^2 := by
  let y := (2:ℝ)^m
  have hy : 1 ≤ y := one_le_pow₀ one_le_two
  have he : Jump.multiplier c d ξ (H * y^3) = Jump.multiplier c d ξ H * y^3 := by
    unfold Jump.multiplier
    ring
  have hs : Real.sqrt (y^3) ≤ y^2 := by
    refine (Real.sqrt_le_sqrt (pow_le_pow_right₀ hy (by decide : 3 ≤ 2*2))).trans_eq ?_
    rw [pow_mul,Real.sqrt_sq (by positivity)]
  change discount c d ξ (H*y^3) L ≤ discount c d ξ H L * y^2
  rw [discount,discount,he,mul_right_comm _ (y^3),mul_right_comm _ (y^3),
    Real.sqrt_mul' _ (by positivity : 0 ≤ y^3),← mul_assoc]
  exact mul_le_mul_of_nonneg_left hs (mul_nonneg (premium_pos L).le (Real.sqrt_nonneg _))

theorem saving (hK : 0 ≤ K) (hM : 2*discount c d ξ H L ≤ (2:ℝ)^((M:ℝ)/20))
    (hjk : j+M ≤ k) (hij : j+31*(j-i) ≤ k) :
    discount c d ξ (H*((2:ℝ)^(j-i))^3) L *
      ((↑(2^k:ℕ):ℝ)/↑(2^j:ℕ))^(-(1/6):ℝ) * (2*K) ≤ (2:ℝ)^(-(M:ℝ)/60)*K := by
  have h₀ : ((M:ℝ)) ≤ ↑(k-j:ℕ) := by exact_mod_cast (show M ≤ k-j by omega)
  have h₁ : 31*(↑(j-i:ℕ):ℝ) ≤ ↑(k-j:ℕ) := by
    exact_mod_cast (show 31*(j-i) ≤ k-j by omega)
  have he : (M:ℝ)/20 + (↑(j-i:ℕ):ℝ)*2 + (↑(k-j:ℕ):ℝ)*(-(1/6)) ≤ -(M:ℝ)/60 := by
    linarith only [h₀,h₁,Nat.cast_nonneg (α := ℝ) M]
  have hh : 2 * discount c d ξ (H*((2:ℝ)^(j-i))^3) L ≤
      (2:ℝ)^((M:ℝ)/20) * ((2:ℝ)^(j-i))^2 := by
    refine (mul_le_mul_of_nonneg_left (discount_cube c d ξ H L _) zero_le_two).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hM (sq_nonneg _)
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_two,quotient (by omega : j ≤ k)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hh
      (by positivity : 0 ≤ ((2:ℝ)^(k-j))^(-(1/6):ℝ))).trans ?_) hK)
  · ring
  refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow_of_exponent_le one_le_two he)
  rw [Real.rpow_add two_pos,Real.rpow_add two_pos,
    Real.rpow_natCast_mul two_pos.le,Real.rpow_natCast_mul two_pos.le,Real.rpow_two]


def cap (B W M : ℕ) : ℝ :=
  Real.logb 2 (max 1 (2/allowance (portion B) * ((2:ℝ)^(W*M))^6))

theorem loss_cost (hl : 4 ≤ l) (hB : 6 ≤ B) (hL : 6 ≤ L) (hl' : l < L)
    (hw : width L * 2^j ≤ 2^k) (hb : B*2^j ≤ 2^k)
    (hC : 54 * slidingConstant * Weak.Lower.expense ≤ B)
    (hξ : 0 < ξ) (hu : ξ * (127:ℝ)^3 ≤ portion B/8)
    (hc : 0 < c) (hi : Remote.Inner betaChi c (2^j))
    (he : 12 * Critical.Drop.axial (XY.freeState betaChi) (L*2^j) ≤ c/2 * level betaChi (2^j)^2)
    (hsep : separated B L (2^k) (2^j)) (hH : 0 < H)
    (hM : 2*discount (portion B) (Remote.factor c) ξ H L ≤ (2:ℝ)^((M:ℝ)/20))
    (hjk : j+M ≤ k) (hij : j+31*(j-i) ≤ k) (hk : k ≤ j+W*M)
    (h : ∀ᶠ P : Side in atTop,
      Labels P ξ (H*((2:ℝ)^(j-i))^3) (2^k) (2^j) l L B) :
    logPrice l k ≤ max (cap B W M) (logPrice l j - (M:ℝ)/60) := by
  have hl₀ : 1 ≤ l := by omega
  have hj₀ : 0 < value l j := zero_lt_one.trans_le (value_ge hl₀ _)
  have ht : 1 ≤ 2^j := one_le_pow₀ one_le_two
  have hf : ∀ᶠ P : Side in atTop, Uniform P (ceiling (portion B) (Remote.factor c) ξ
      (H*((2:ℝ)^(j-i))^3) (2*value l j) L (2^k) (2^j)) l (2^k) := by
    filter_upwards [twice hl₀ (2^j),eventual_full (2^k),h,
      Susceptibility.Kernel.tendsto_side.eventually (eventually_gt_atTop (2*(4*2^k)))]
      with P hp hfull hlabels hP
    exact jump ht hL hl hl' hw hB hC hb hi hc he (by positivity) (by positivity)
      hξ hu hsep hP hfull hlabels hp
  have ha := allowance_pos (portion_pos (show 1 ≤ B by omega))
  refine quote_mono hj₀ (zero_lt_one.trans_le (value_ge hl₀ _))
    ((price_le hf).trans (max_le ((le_max_left ..).trans (le_max_left ..)) ?_))
  rw [ceiling]
  refine max_le_max ?_ (saving hj₀.le hM hjk hij)
  refine le_trans ?_ (le_max_right ..)
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_two,quotient (by omega : j ≤ k)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_right₀ one_le_two (by omega)) 6) (by positivity)


open Scaling.Thermal.Length.Marked.Series (base indices)
local notation "χ" => dyadicLog (X betaChi)

theorem loss_of_labels (hα : 0 < α)
    (hlabel : ∀ ξ > (0:ℝ), ∃ ε > (0:ℝ), ∀ᶠ L : ℕ in atTop,
      ∃ H > (0:ℝ), ∀ l B i j k : ℕ, 4 ≤ l → l < L → L * 2^j ≤ 2^k →
        i+10 ≤ j → IsRecord χ (1+α) i → IsRecord χ (1+α) j →
        relative j ≤ ε * relative i →
        ∀ᶠ P : Side in atTop, Labels P ξ (H*((2:ℝ)^(j-i))^3) (2^k) (2^j) l L B) :
    ∃ ε > (0:ℝ), ∀ l ≥ 4, Loss (logPrice l) relative (indices χ (1+α)) ε := by
  obtain ⟨B,hB,hC⟩ := Weak.Lower.exists_ratio
  have hp := portion_pos (by omega : 1 ≤ B)
  let ξ := (portion B/8) / (127:ℝ)^3
  have hξ : 0 < ξ := by unfold ξ; positivity
  have hu : ξ * (127:ℝ)^3 ≤ portion B/8 := (div_mul_cancel₀ _ (by positivity)).le
  obtain ⟨ε,hε,hs⟩ := hlabel ξ hξ
  let U := (2:ℝ)^(1+α)
  have hU : 0 < U := by unfold U; positivity
  obtain ⟨c,hc,T,_,hi⟩ := Remote.inner_of_regular hU
  obtain ⟨L₀,hL₀,he⟩ := Remote.enlargement hc
  have hreg (j) (hj : IsRecord χ (1+α) j) :
      Charge.Regular (X betaChi) (1+α) U (2^j) :=
    base (β := Label.critical) (by positivity) hj
  refine ⟨ε,hε,?_⟩
  intro l hl W
  obtain ⟨L,⟨H,hH,h⟩,hL,hl'⟩ :=
    (hs.and ((eventually_ge_atTop L₀).and (eventually_gt_atTop l))).exists
  obtain ⟨R,hw,hR,hsep⟩ := Region.Interval.scale hB U L
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))
  have hlarge : Tendsto (fun M : ℕ => (2:ℝ)^((M:ℝ)/20)) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one 2 one_lt_two).comp
      (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num))
  filter_upwards [hpow.eventually_ge_atTop R,hpow.eventually_ge_atTop L,
    hlarge.eventually_ge_atTop (2*discount (portion B) (Remote.factor c) ξ H L)]
    with M hm hm' hM
  refine ⟨cap B W M,?_⟩
  filter_upwards [hpow.eventually_ge_atTop T] with j hj hj' i hi' k hk' hij hjk hk hgap hq
  have he₀ : 2^M * 2^j ≤ 2^k := by
    rw [← pow_add,add_comm]
    exact Nat.pow_le_pow_right (by decide) hjk
  have hr := (Nat.mul_le_mul_right _ hm).trans he₀
  have ht := hi Label.critical _ hj
    (Delay.linear_history (by linarith only [hα] : 1 ≤ 1+α) hU (hreg j hj'))
  exact loss_cost hl hB (hL₀.trans hL) hl'
    ((Nat.mul_le_mul_right _ hw).trans hr) ((Nat.mul_le_mul_right _ hR).trans hr)
    hC hξ hu hc ht (he L hL Label.critical _ (one_le_pow₀ one_le_two))
    (hsep α hα.le k j (hreg k hk') hr) hH hM hjk hgap hk
    (h l B i j k hl hl' ((Nat.mul_le_mul_right _ hm').trans he₀) hij hi' hj' hq)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Suffix
end
