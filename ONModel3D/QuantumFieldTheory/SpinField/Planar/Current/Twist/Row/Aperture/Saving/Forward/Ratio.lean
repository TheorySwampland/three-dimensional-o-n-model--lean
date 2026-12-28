module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward.Scale

/-! On a flat sequence the three-halves exponent is attained by
the charge amplitude. The strict lower power of the ordinary box
sum therefore forces a loss in the ratio of the two harmonics. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward

open Filter NonGaussian StatisticalMechanics.PhaseDiagram Scaling.Record
open NonGaussian.Threshold (axial axial_pos betaChi_pos free_at_chi)
open NonGaussian.Qualification (amplitude amplitude_pos)
open Scaling.Record.Axis (volumeWeight)
open Scaling.Thermal.Length (relative)

local notation "ν" => XY.freeState betaChi

variable {j k : ℕ} {p A F M ε : ℝ}

theorem charge_drop (hM : 0 < M) (hk : k ≤ j)
    (hw : volumeWeight ν j ≤ M * volumeWeight ν (j-k)) :
    ((2:ℝ)^k)^(3/2:ℝ) * amplitude ν (2^j) ≤
      Real.sqrt M * amplitude ν (2^(j-k)) := by
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (amplitude_pos free_at_chi _).le)
  rw [mul_pow,mul_pow,Real.sq_sqrt hM.le,← Real.rpow_mul_natCast (by positivity),
    show (3/2:ℝ) * (↑(2:ℕ):ℝ) = 3 by norm_num,Real.rpow_ofNat]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((2:ℝ)^(j-k))^3)
  rw [← mul_assoc,← mul_pow,← pow_add,Nat.sub_add_cancel hk,mul_left_comm _ M,
    ← Contact.weight_eq free_at_chi,← Contact.weight_eq free_at_chi]
  exact hw

private theorem scale (hp : 3/2 < p) (he : 0 < ε) (M F : ℝ) :
    ∀ᶠ k : ℕ in atTop,
      Real.sqrt M * (F*((2:ℝ)^k)^(3-p)) ≤ ε * ((2:ℝ)^k)^(3/2:ℝ) := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hp)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  filter_upwards [ht.eventually_ge_atTop (Real.sqrt M * F / ε)] with k hk
  change Real.sqrt M * F / ε ≤ ((2:ℝ)^k)^(p-3/2) at hk
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right ((div_le_iff₀' he).mp hk) (by positivity)).trans_eq ?_
  rw [mul_assoc,← Real.rpow_add (by positivity),show p-3/2+(3-p) = 3/2 by ring]

private theorem ratio_at (hM : 0 < M) (hk : k ≤ j)
    (hw : volumeWeight ν j ≤ M * volumeWeight ν (j-k))
    (hg : axial ν (2^(j-k)) ≤ F*((2:ℝ)^k)^(3-p)*axial ν (2^j))
    (hs : Real.sqrt M * (F*((2:ℝ)^k)^(3-p)) ≤ ε * ((2:ℝ)^k)^(3/2:ℝ)) :
    relative betaChi j ≤ ε * relative betaChi (j-k) := by
  have h₁ := amplitude_pos free_at_chi (2^(j-k))
  have h₂ := axial_pos free_at_chi (2^j)
  have h₃ := axial_pos free_at_chi (2^(j-k))
  change amplitude ν (2^j) / axial ν (2^j) ≤
    ε * (amplitude ν (2^(j-k)) / axial ν (2^(j-k)))
  rw [← mul_div_assoc,div_le_div_iff₀ h₂ h₃]
  apply le_of_mul_le_mul_left _ (show 0 < ((2:ℝ)^k)^(3/2:ℝ) by positivity)
  rw [← mul_assoc]
  refine (mul_le_mul (charge_drop hM hk hw) hg h₃.le (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right hs (mul_pos h₁ h₂).le).trans_eq ?_)
  · ring
  ring

theorem ratio {u : ℕ → ℕ} (hp : 3/2 < p) (hA : 0 < A)
    (hg : ∀ R, Charge.Regular (boxSum ν) p A R)
    (hM : 0 < M) (hf : Contact.Flat ν u M) (hu : Tendsto u atTop atTop) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n in atTop,
      relative betaChi (u n) ≤ ε * relative betaChi (u n-k) := by
  obtain ⟨_,F,_,_,h⟩ := Axis.axial_powers free_at_chi (q := 2) (by linarith only [hp]) hA
    Critical.slidingConstant_pos hg (fun r R hr hrR => by
      rw [Real.rpow_two]
      exact Axis.quadratic free_at_chi hr hrR)
  filter_upwards [scale hp he M F] with k hs
  filter_upwards [hu.eventually (eventually_ge_atTop k),hf k] with n hn hw
  refine ratio_at hM hn hw ?_ hs
  have h₁ : (2:ℕ)^(u n-k) ≤ 2^(u n) := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  have h₂ := (h _ _ (one_le_pow₀ one_le_two) h₁).2
  have h₃ : (↑(2^(u n):ℕ):ℝ) / ↑(2^(u n-k):ℕ) = (2:ℝ)^k := by
    push_cast
    rw [div_eq_iff (by positivity),← pow_add,Nat.add_sub_of_le hn]
  rwa [h₃] at h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward
end
