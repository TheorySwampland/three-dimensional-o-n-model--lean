module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Slice.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Profile.Scope
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Compare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At a selected scale, slow growth of the saved loss gives the
charge bound at the profile exponent itself. Increasing the tilt of
the inner envelope only reduces the width. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History

open NonGaussian Budget Threshold Qualification Long.Range Filter
open Long.Profile (gain Selected Scope Quiet)
open Critical (pointDecayConstant)
open NearLeg (width width_pos)

variable {ν : State} {η ρ γ C : ℝ} {j v : ℕ}

private theorem width_bound (hν : IsFreeBoundaryState betaChi ν) (hC : 0 < C)
    (hreg : Charge.Regular (amplitude ν) (-γ) C (2^v)) (hγ : γ ≤ ρ) (hj : j ≤ v) :
    width ν ρ (v-j) ≤ C * (2:ℝ)^(γ*j) * amplitude ν (2^v) := by
  have ha := amplitude_pos hν (2^v)
  apply (Real.logb_le_logb one_lt_two (width_pos hν ρ (v-j)) (by positivity)).mp
  rw [width, ← smooth_charge hν, Real.logb_mul (by positivity) ha.ne',
    Real.logb_mul hC.ne' (by positivity), Real.logb_rpow (by norm_num) (by norm_num)]
  refine (smooth_anti _ hγ _).trans (smooth_le_iff.mpr ?_)
  intro i hi
  have hh := regular_log (amplitude_pos hν) hC hreg (hi.trans (Nat.sub_le _ _))
  rw [Nat.cast_sub hj]
  simp only [charge, dyadicLog] at hh ⊢
  linarith only [hh]

private theorem relax (hν : IsFreeBoundaryState betaChi ν) (hC : 0 < C)
    (hreg : Charge.Regular (amplitude ν) (-γ) C (2^v)) (hγ : γ ≤ ρ) :
    Charge.Regular (amplitude ν) (-ρ) C (2^v) := by
  intro r hr hrv
  have hx : 0 < (r : ℝ) / (2^v : ℕ) := div_pos (Nat.cast_pos.mpr hr) (by positivity)
  have hy : (r : ℝ) / (2^v : ℕ) ≤ 1 := (div_le_one (by positivity)).mpr (Nat.cast_le.mpr hrv)
  exact (hreg r hr hrv).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hx hy (neg_le_neg hγ)) hC.le) (amplitude_pos hν _).le)

theorem profile (hν : IsFreeBoundaryState betaChi ν) (hη : 0 < η) (hη' : η < 1/8)
    {P : ℕ → Prop} (hp : ∀ n, P n → Selected ν η n)
    (hs : ∀ n, P n → Slow (saved ν (3-η/2)) (η/2) n) (hq : Quiet ν P) :
    Scope ν η P := by
  obtain ⟨C,hC,hreg⟩ := narrow hν (p := 1+η) (ρ := 3-η/2)
    (by linarith only [hη]) (by linarith only [hη']) (by linarith only [hη])
    (by linarith only [hη]) (half_pos hη)
  have hc := zero_lt_one.trans_le hC
  have ht (v : ℕ) (hv : P v) : Charge.Regular (amplitude ν) (-(gain η)) C (2^v) := by
    rw [show gain η = 3 - (1+η) + η/2 by unfold gain; ring]
    exact hreg v (hp v hv) (hs v hv)
  refine ⟨hp, ?_, ⟨11/4,by norm_num,by norm_num,C,hc,Eventually.of_forall fun v hv =>
    relax hν hc (ht v hv) (by unfold gain; linarith only [hη])⟩, hq⟩
  obtain ⟨A,hA,ha⟩ := axial_lower hν
  refine ⟨23/8, max (pointDecayConstant/A) C, by linarith only [hη], by norm_num,
    hc.trans_le (le_max_right ..), fun k => ?_⟩
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop 3] with v hk h₃ hv j hj
  have hjv := hj.trans hk
  have sel := hp v hv
  refine ⟨hjv, (sel.magnetic hν hη.le hjv hA (ha v h₃ (sel.weak hη.le))).trans ?_,
    (width_bound hν hc (ht v hv) (by unfold gain; linarith only [hη]) hjv).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..)
      (by positivity)) (axial_pos hν _).le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..)
    (by positivity)) (amplitude_pos hν _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History
