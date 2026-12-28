module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Volume.Upper
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Inner

/-! Normalize a dyadic subwindow in the units of an arbitrary
integer radius. Only a one-sided charge estimate at the outer radius
is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Scaling.Thermal Scaling.Thermal.Length
open NonGaussian XY
open Scaling.Collision.Fusion (A B)
open Scaling.Thermal.Length.Ratio
open NearLeg (width)
open Scaling.Collision.Fusion.Estimate (H)
open Critical (slidingConstant slidingConstant_pos)

variable {F ρ : ℝ} {s t j : ℕ}

theorem dyadic {J : ℕ} (ht : 16 * 2^J ≤ t) :
    ∃ j ≥ J, 16 * 2^j ≤ t ∧ t ≤ 32 * 2^j := by
  have hd : 2^J ≤ t / 16 := (Nat.le_div_iff_mul_le (by decide : 0 < 16)).mpr
    ((Nat.mul_comm _ _).le.trans ht)
  have hp := (show 0 < (2:ℕ)^J by positivity).trans_le hd
  let j := Nat.log 2 (t/16)
  have hu : t / 16 < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  refine ⟨j,?_,?_,?_⟩
  · exact Nat.le_of_lt_succ ((pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).lt_iff_lt.mp
      (hd.trans_lt hu))
  · rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 16)).mp (Nat.pow_log_le_self _ hp.ne')
  · exact ((Nat.div_lt_iff_lt_mul (by decide : 0 < 16)).mp hu).le.trans_eq
      (by rw [pow_succ]; ring)

theorem density_larger (β : Band) (hs : 0 < s) (ht : s ≤ t) :
    A (freeState β) t ≤ slidingConstant * A (freeState β) s := by
  have hn := Return.Active.band β
  have h := Critical.sliding_of_reflection hn.regular.reflection
    hn.regular.symmetric hn.regular.nonneg hs ht
  have ha : 0 ≤ boxSum (freeState β) t := (Critical.susceptibility_pos hn.regular.nonneg t).le
  have hz := div_le_div_of_nonneg_left (show 0 ≤ (1:ℝ) from zero_le_one)
    (show 0 < (s:ℝ) by positivity) (Nat.cast_le.mpr ht)
  have hp := hs.trans_le ht
  rw [A, A]
  calc
    _ = (1/(t:ℝ)) * (boxSum (freeState β) t / (t:ℝ)^2) := by field_simp
    _ ≤ (1/(s:ℝ)) * (slidingConstant * (boxSum (freeState β) s / (s:ℝ)^2)) :=
      mul_le_mul hz h (by positivity) (by positivity)
    _ = _ := by field_simp

def enlarge (ρ F : ℝ) := F * (32:ℝ)^ρ

theorem enlarge_one (hρ : 0 ≤ ρ) (hF : 1 ≤ F) : 1 ≤ enlarge ρ F :=
  one_le_mul_of_one_le_of_one_le hF (Real.one_le_rpow (by norm_num) hρ)

theorem change_radius (hρ : 0 ≤ ρ) (β : Band) (hs : 0 < s) (ht : s ≤ t) (hT : t ≤ 32*s)
    (hF : 1 ≤ F) (hr : Charge.Regular (B (freeState β)) (-ρ) F t) :
    B (freeState β) s ≤ enlarge ρ F * B (freeState β) t ∧
      Charge.Regular (B (freeState β)) (-ρ) (enlarge ρ F) s := by
  have hp := hs.trans_le ht
  have hh := Return.Active.band β
  have hf := zero_lt_one.trans_le hF
  have he : ((t:ℝ) / s)^ρ ≤ (32:ℝ)^ρ :=
    Real.rpow_le_rpow (by positivity) ((div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hT))
      hρ
  have aux (r : ℕ) (h₁ : 1 ≤ r) (h₂ : r ≤ s) :
      B (freeState β) r ≤ enlarge ρ F * ((r:ℝ)/s)^(-ρ) * B (freeState β) t := by
    have hz : ((r:ℝ)/t)^(-ρ) =
        ((t:ℝ)/s)^ρ * ((r:ℝ)/s)^(-ρ) := by
      rw [Real.rpow_neg_eq_inv_rpow, Real.rpow_neg_eq_inv_rpow, inv_div, inv_div,
        ← Real.mul_rpow (by positivity) (by positivity), div_mul_div_cancel₀ (by positivity)]
    refine (hr r h₁ (h₂.trans ht)).trans ?_
    rw [hz, ← mul_assoc F]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he hf.le) (by positivity)) (hh.amplitude_pos _).le
  constructor
  · simpa only [div_self (show (s:ℝ) ≠ 0 by positivity),Real.one_rpow,mul_one] using aux s hs le_rfl
  intro r h₁ h₂
  refine (aux r h₁ h₂).trans ?_
  exact mul_le_mul_of_nonneg_left (hh.amplitude_antitone ht)
    (mul_nonneg (zero_le_one.trans (enlarge_one hρ hF)) (by positivity))

theorem far_record (hρ : 0 ≤ ρ) (hh' : ρ < 3) (hF : 1 ≤ F) :
    ∃ K > (0:ℝ), ∀ (β : Band) (j : ℕ), 1 ≤ j →
      let ν := XY.freeState (β:ℝ)
      let s := (2:ℕ)^j
      Charge.Regular (B ν) (-ρ) F s → ∀ x u v : Site,
      (s:ℝ)/2 ≤ dist x u → (s:ℝ)/2 ≤ dist x v → H ν x u v ≤ K * A ν s * B ν s := by
  obtain ⟨Z,hZ,hz⟩ := Ratio.Window.uniform hρ hh'
  have hz' := zero_lt_one.trans_le hZ
  have hf := zero_lt_one.trans_le hF
  have hS := slidingConstant_pos
  refine ⟨Z * slidingConstant * 8 * ((2:ℝ)^ρ * F),by positivity,?_⟩
  intro β j hj ν s hr x u v hu hv
  have ht : 2^(j-1) ≤ s := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  have he : s = 2 * 2^(j-1) := by
    unfold s
    rw [← pow_succ', Nat.sub_add_cancel hj]
  have hh : (s:ℝ)/2 = (↑(2^(j-1):ℕ):ℝ) := by
    rw [he, Nat.cast_mul, Nat.cast_two, mul_div_cancel_left₀ _ two_ne_zero]
  rw [hh] at hu hv
  have hn := Return.Active.band β
  have ha : A ν (2^(j-1)) ≤ 8 * A ν s := by
    simpa only [Nat.cast_two, show (2:ℝ)^3 = 8 by norm_num] using
      density_smaller β (by positivity) ht he.le
  have hw : width ν ρ (j-1) ≤ ((2:ℝ)^ρ * F) * B ν s := by
    have he' : (2:ℝ)^j / 2^(j-1) = 2 := by
      rw [div_eq_iff (by positivity), ← pow_succ', Nat.sub_add_cancel hj]
    have hl := Long.Range.dyadicWeight_scale (B ν) ρ (Nat.sub_le j 1)
    rw [he'] at hl
    exact hl.trans ((mul_le_mul_of_nonneg_left (Mark.width_same hr)
      (show 0 ≤ (2:ℝ)^ρ by positivity)).trans_eq (mul_assoc ..).symm)
  have hp := Mark.one_leg hn hZ (hz β) le_rfl hu hv
  exact hp.trans ((mul_le_mul (mul_le_mul_of_nonneg_left ha (mul_pos hz' hS).le) hw
    (hn.width_pos _ _).le (mul_nonneg (mul_pos hz' hS).le
      ((hn.A_pos (by positivity)).le.trans ha))).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal
end
