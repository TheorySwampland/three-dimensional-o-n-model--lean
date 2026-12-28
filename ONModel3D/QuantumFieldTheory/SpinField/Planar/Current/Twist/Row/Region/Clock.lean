module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Clock.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Scan

/-! Three ordinary records supply both kinds of history needed by
the stopped comparison. The ratio threshold is fixed before choosing
the enlargement, and no delay at the final radius is necessary. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Clock

open Filter NonGaussian Budget StatisticalMechanics.PhaseDiagram
open NonGaussian.Threshold (betaChi_pos free_at_chi)
open Scaling.Thermal.Length (X)
open Scaling.Thermal.Length.Marked.Series (indices base)
open Scaling.Thermal.Length.Weak.Lower (portion portion_pos)
open Suffix (Bound Time logPrice relative)
local notation "χ" => dyadicLog (X betaChi)

variable {α ε : ℝ} {l : ℕ}

theorem time (hα : 0 < α) (hα' : α < 1/2) (hε : 0 < ε)
    (h : Envelope (1+α) (max ((2:ℝ)^(1+α)) ε⁻¹)) :
    ∃ r ≥ 4, ∃ B ≥ 1, Time (logPrice r) relative (indices χ (1+α)) ε B 0 := by
  let U := max ((2:ℝ)^(1+α)) ε⁻¹
  have hU : 0 < U := lt_of_lt_of_le (by positivity) (le_max_left ..)
  have hreg (i : ℕ) (hi : IsRecord χ (1+α) i) :
      Charge.Regular (X betaChi) (1+α) U (2^i) := by
    have ht := base (β := Label.critical) (by positivity) hi
    have hX := Scaling.Thermal.Length.positive (β := betaChi) ⟨betaChi_pos,le_rfl⟩ (2^i)
    intro n hn hn'
    exact (ht n hn hn').trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)) hX.le)
  let ρ := 3-α/2
  have hρ : 0 ≤ ρ := by unfold ρ; linarith only [hα']
  have hρ' : ρ < 3 := by unfold ρ; linarith only [hα]
  obtain ⟨F,hF,hcharge⟩ := IntegerCharge.Growth.History.regular
    free_at_chi (by linarith only [hα] : 1 < 1+α) hρ hρ' (by unfold ρ; linarith only [hα])
  obtain ⟨e,he,K,hK,L₁,_,hdiag⟩ := Label.Diagonal.uniform hρ hρ' hF
  obtain ⟨c,hc,T,_,hi⟩ := Scaling.Thermal.Length.Remote.inner_of_regular hU
  obtain ⟨L₂,h₂,hwide⟩ := Scaling.Thermal.Length.Remote.enlargement hc
  obtain ⟨B,L₀,hB,_,hcost⟩ := h
  let r := max 4 L₀
  have hr : 4 ≤ r := le_max_left ..
  let L := max (max L₁ L₂) (r+1)
  have hL₁ : L₁ ≤ L := (le_max_left ..).trans (le_max_left ..)
  have hL₂ : L₂ ≤ L := (le_max_right ..).trans (le_max_left ..)
  have hL : 6 ≤ L := h₂.trans hL₂
  have hr' : r < L := Nat.lt_of_succ_le (le_max_right ..)
  obtain ⟨A,hA,hA'⟩ := Scaling.Thermal.Length.Weak.Lower.exists_ratio
  have hp := portion_pos (by omega : 1 ≤ A)
  let ξ := (portion A/8)/(127:ℝ)^3
  have hξ : 0 < ξ := by unfold ξ; positivity
  have hu : ξ * (127:ℝ)^3 ≤ portion A/8 := (div_mul_cancel₀ _ (by positivity)).le
  obtain ⟨C,hC,K₀,_,h⟩ := hcost r le_rfl L (by omega) (portion A) hp
  obtain ⟨R,hw,ha,hsep⟩ := Region.Interval.scale hA U L
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))
  have hlarge : Tendsto (fun M : ℕ => (2:ℝ)^((M:ℝ)/30)) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one 2 one_lt_two).comp
      (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num))
  refine ⟨r,hr,B,hB,fun W => ?_⟩
  filter_upwards [hpow.eventually_ge_atTop R,
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1:ℝ) < 2)).eventually_ge_atTop K₀,
    hlarge.eventually_ge_atTop (2 * rate (portion A) e ξ K C L)] with M hm hm' hM
  refine ⟨cap C B W M,?_⟩
  filter_upwards [hpow.eventually_ge_atTop T] with j hj hj' i hi' k hk' hjk hk hgap hq
  have hij : i ≤ j := by omega
  have hjk' : j ≤ k := by omega
  have hscale : R*2^j ≤ 2^k := by
    refine (Nat.mul_le_mul_right _ hm).trans ?_
    rw [← pow_add,add_comm]
    exact Nat.pow_le_pow_right (by decide) hjk
  have hratio : K₀ ≤ (2:ℝ)^k/2^j := by
    rw [Region.Interval.quotient hjk']
    exact hm'.trans (pow_le_pow_right₀ one_le_two (by omega))
  have hdist : (2:ℝ)^i * ((2:ℝ)^k/2^j)^B ≤ (2:ℝ)^k := by
    rw [Region.Interval.quotient hjk',← pow_mul,← pow_add,Nat.mul_comm (k-j)]
    exact pow_le_pow_right₀ one_le_two (hgap.trans hjk')
  have hrel : relative i ≤ U * relative j := by
    have hpos : 0 ≤ relative j := div_nonneg
      (Qualification.amplitude_pos free_at_chi _).le (sq_nonneg _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) hpos)
    rw [← div_eq_inv_mul,le_div_iff₀' hε]
    exact hq.le
  have ht := hi Label.critical _ hj
    (Delay.linear_history (by linarith only [hα] : 1 ≤ 1+α) hU (hreg j hj'))
  exact quote hr hA hL hr'
    ((Nat.mul_le_mul_right _ hw).trans hscale) ((Nat.mul_le_mul_right _ ha).trans hscale)
    hA' hξ hu hc ht (hwide L hL₂ Label.critical _ (one_le_pow₀ one_le_two))
    (hsep α hα.le k j (hreg k hk') hscale) hK he hC.le hM hjk (by omega)
    ((hdiag K le_rfl L hL₁).2 _ (one_le_pow₀ one_le_two) (hcharge j hj'))
    (h i j k hij hjk' hratio hdist hrel (hreg i hi') (hreg j hj') (hreg k hk'))

theorem bound (hl : 4 ≤ l) (hα : 0 < α) (hα' : α < 1/12)
    (h : ∀ C₀ ≥ (1:ℝ), Envelope (1+α) C₀) : Bound l α := by
  refine Scan.bound hl hα hα' fun ε hε => ?_
  have hU : 1 ≤ (2:ℝ)^(1+α) := Real.one_le_rpow one_le_two (by positivity)
  obtain ⟨r,hr,B,hB,ht⟩ := time hα (by linarith) hε (h _ (hU.trans (le_max_left ..)))
  exact ⟨r,hr,B,hB,0,ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Clock
