module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Meeting.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Meeting.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Record.Envelope

/-! At the critical temperature, a positive fourth deficit at the right
endpoint forces ordinary growth at rate three halves, plus half of
the increment of the saved loss. No deficit at the left endpoint or
at an intermediate radius is required. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Meeting

open Critical (pointDecayConstant pointDecayConstant_pos)
open Filter NonGaussian Budget StatisticalMechanics.PhaseDiagram
open NonGaussian.Threshold (betaChi_pos free_at_chi boxDensity boxDensity_pos)
open NonGaussian.Qualification (amplitude amplitude_pos)
open NonGaussian.Long.Range (regular_log regular_iff_weight dyadicWeight_le_weight)
open IntegerCharge.Growth.History (charge saved)
open Scaling.Thermal Scaling.Thermal.Length
open Scaling.Thermal.Length.Newton.Contact (Roots)
open Region.Sparse (critical)

local notation "ν" => XY.freeState betaChi
local notation "X₀" => X betaChi
variable {α H ρ ε c U C K : ℝ} {i j l : ℕ}

/-- Extend a dyadic lower bound to the entire zero-mass window. -/
private theorem zero_window (hc : 0 < c)
    (hl : ∀ j : ℕ, c * boxDensity ν (2^j) ≤ g betaChi j) :
    Density 0 (c/8) := by
  intro β hb s hs hm
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have hβ : β = betaChi := hb.2.eq_or_lt.resolve_right fun ht =>
    hm.not_gt (mul_pos hs' (m_pos ⟨(in_band hb).1,ht⟩))
  subst β
  let j := Nat.log 2 s + 1
  have h₁ : s ≤ 2^j := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) s).le
  have h₂ : (2:ℕ)^j ≤ 2*s := by
    rw [show j = Nat.log 2 s+1 from rfl,pow_succ,mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have hv : (↑(2^j:ℕ):ℝ)^3 ≤ 8 * (s:ℝ)^3 := by
    calc
      _ ≤ (2 * (s:ℝ))^3 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast h₂) _
      _ = _ := by ring
  have h₃ : boxDensity ν s ≤ 8 * boxDensity ν (2^j) := by
    unfold boxDensity
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have hx := Threshold.boxSum_mono free_at_chi h₁
    have hy := Threshold.boxSum_pos free_at_chi s
    linarith only [mul_le_mul_of_nonneg_left hv hy.le,
      mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ (s:ℝ)^3)]
  refine le_trans ?_ ((hl j).trans (Threshold.axial_antitone free_at_chi h₁))
  rw [div_mul_eq_mul_div,div_le_iff₀ (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_left h₃ hc.le]

private theorem log_pair (hc : 0 < c) (hU : 0 < U) (hC : 0 < C)
    (hl : c * boxDensity ν (2^i) ≤ g betaChi i)
    (hu : g betaChi j ≤ pointDecayConstant * boxDensity ν (2^j))
    (hr : Charge.Regular (amplitude ν) (-ρ) C (2^j))
    (hm : g betaChi i ^ 2 * relative betaChi i ≤
      U * ((2:ℝ)^j/2^i)^3 * (g betaChi j * NearLeg.width ν ρ j)) :
    charge ν i - charge ν j ≤ dyadicLog X₀ j - dyadicLog X₀ i +
      (Real.logb 2 U + Real.logb 2 C + Real.logb 2 pointDecayConstant - Real.logb 2 c) := by
  have ha (k : ℕ) := amplitude_pos free_at_chi (2^k)
  have hg (k : ℕ) : 0 < g betaChi k := free_axial_pos betaChi_pos _
  have hd (k : ℕ) := boxDensity_pos free_at_chi (by positivity : 0 < (2:ℕ)^k)
  have hw := NearLeg.width_pos free_at_chi ρ j
  have he : NearLeg.width ν ρ j ≤ C * amplitude ν (2^j) :=
    (dyadicWeight_le_weight ..).trans ((regular_iff_weight (by positivity)).mp hr)
  have h₁ := Real.logb_le_logb_of_le one_lt_two (mul_pos hc (hd i)) hl
  have h₂ := Real.logb_le_logb_of_le one_lt_two (hg j) hu
  have h₃ := Real.logb_le_logb_of_le one_lt_two hw he
  have h₄ := Real.logb_le_logb_of_le one_lt_two
    (mul_pos (sq_pos_of_pos (hg i)) (relative_pos betaChi_pos i)) hm
  rw [Real.logb_mul hc.ne' (hd i).ne',Qualification.log_density free_at_chi] at h₁
  rw [Real.logb_mul pointDecayConstant_pos.ne' (hd j).ne',
    Qualification.log_density free_at_chi] at h₂
  rw [Real.logb_mul hC.ne' (ha j).ne'] at h₃
  rw [Real.logb_mul (sq_pos_of_pos (hg i)).ne' (relative_pos betaChi_pos i).ne',
    Real.logb_mul (by positivity) (mul_pos (hg j) hw).ne',Real.logb_mul hU.ne' (by positivity),
    Real.logb_mul (hg j).ne' hw.ne',Real.logb_pow,Real.logb_pow,
    Real.logb_div (by positivity) (by positivity),logb_two_pow,logb_two_pow,
    show relative betaChi i = amplitude ν (2^i) / g betaChi i from rfl,
    Real.logb_div (ha i).ne' (hg i).ne'] at h₄
  push_cast at h₄
  change Real.logb 2 c + (dyadicLog X₀ i - 3*i) ≤ _ at h₁
  change _ ≤ Real.logb 2 pointDecayConstant + (dyadicLog X₀ j - 3*j) at h₂
  unfold charge dyadicLog at *
  linarith only [h₁,h₂,h₃,h₄]

private theorem charge_growth (hl : 4 ≤ l) (hK : 0 ≤ K) (hr : Roots 0 K l)
    (hα : 0 < α) (hH : 1 ≤ H)
    (hu : ∀ j : ℕ, Charge.Regular X₀ (1+α) H (2^j))
    (hρ : 0 ≤ ρ) (hr' : ρ < 3) (hC : 1 ≤ C)
    (hc : ∀ j : ℕ, Charge.Regular (amplitude ν) (-ρ) C (2^j)) (hε : 0 < ε) :
    ∃ B : ℝ, ∀ i j : ℕ, i ≤ j → ε ≤ Charge.gap ν (2^j) →
      charge ν i - charge ν j ≤ dyadicLog X₀ j - dyadicLog X₀ i + B := by
  obtain ⟨c,hc',ha⟩ := Marked.Transfer.density hα (zero_lt_one.trans_le hH)
  have hdy (j : ℕ) : c * boxDensity ν (2^j) ≤ g betaChi j ∧
      g betaChi j ≤ pointDecayConstant * boxDensity ν (2^j) := ha critical j (hu j)
  have hd := zero_window hc' fun j => (hdy j).1
  have hp : 0 < c/8 := by positivity
  obtain ⟨J,U,hU,hm⟩ := pair hd hp hl hK hr hε hC (split hρ hr' hp hd)
  have hC' := zero_lt_one.trans_le hC
  let B := Real.logb 2 U + Real.logb 2 C + Real.logb 2 pointDecayConstant - Real.logb 2 c
  refine ⟨max B (Real.logb 2 C + ρ*J),fun i j hij hgap => ?_⟩
  rcases le_or_gt (i+J) j with hs|hs
  · have hw : (2:ℝ)^j * m betaChi ≤ 0 := by rw [m_betaChi,mul_zero]
    have hk := hm critical i j hs hw hgap (hc i)
    exact (log_pair hc' hU hC' (hdy i).1 (hdy j).2 (hc j) hk).trans
      (add_le_add le_rfl (le_max_left ..))
  have hb : (j:ℝ) - i ≤ J := by
    rw [sub_le_iff_le_add,add_comm]
    exact_mod_cast hs.le
  have he : dyadicLog X₀ i ≤ dyadicLog X₀ j :=
    Real.logb_le_logb_of_le one_lt_two (Threshold.boxSum_pos free_at_chi _)
      (Threshold.boxSum_mono free_at_chi (Nat.pow_le_pow_right (by decide) hij))
  have hk := regular_log (amplitude_pos free_at_chi) hC' (hc j) hij
  exact hk.trans (le_add_of_nonneg_of_le (sub_nonneg.mpr he)
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hb hρ)).trans (le_max_right ..)))

/-- Uniform ordinary growth at positive-deficit terminal radii.
The additive error is independent of both endpoints. -/
theorem growth (hl : 4 ≤ l) (hK : 0 ≤ K) (hr : Roots 0 K l)
    (hα : 0 < α) (hα' : α < 1/8) (hH : 1 ≤ H)
    (hu : ∀ j : ℕ, Charge.Regular (X betaChi) (1+α) H (2^j))
    (hρ : 3-α < ρ) (hr' : ρ < 3) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ i j : ℕ, i ≤ j → ε ≤ Charge.gap ν (2^j) →
      3/2*((j:ℝ)-i) + (saved ν ρ j - saved ν ρ i)/2 ≤
        dyadicLog (X betaChi) j - dyadicLog (X betaChi) i + C := by
  obtain ⟨C,hC,hc⟩ := Record.regular hα hα' hH hu hρ hr'
  obtain ⟨A,_,ha⟩ := Record.compare hα hα' hH hu hρ hr'
  obtain ⟨B,hb⟩ := charge_growth hl hK hr hα hH hu (by linarith only [hα',hρ]) hr' hC hc hε
  have h (n : ℕ) : |saved ν ρ n - (dyadicLog X₀ n - 3*n - charge ν n)| ≤ A := ha n
  refine ⟨A+B/2,fun i j hij hg => ?_⟩
  linarith only [(abs_le.mp (h i)).1,(abs_le.mp (h j)).2,hb i j hij hg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Meeting
