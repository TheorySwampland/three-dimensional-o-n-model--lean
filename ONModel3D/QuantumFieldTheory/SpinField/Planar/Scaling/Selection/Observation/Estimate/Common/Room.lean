module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Timing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Report
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Weight

/-! All local network entries fit inside the actual prediction cube
of each occupied shell, including the innermost one. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common

open Critical Filter Cover Stress.Fixed.Construction
open Equator.Peak.Wall (terminal tendsto_terminal)
open Mesh (depth length Parameters depth_one reportScale_le_one)
open Speed (spacing error)
open Contact (width)
open scoped Topology

variable {t s h α β ξ σ A : ℝ} {m : ℕ} {d : ℤ} {z : Site}

private theorem terminal_ratio (u : Sizes (spacing t) s h m)
    (hm : 4096 ≤ m) (hz : z ∈ offsets (spacing t) m (horizon (spacing t) s) d) :
    (terminal t:ℝ) ≤ 16000 / s^2 * reach t d := by
  have hs := u.positive
  have h₁ := (u.radii hz).1
  have h₂ := (reach_bounds hm hz).2.1
  have h₃ : (spacing t).val * (terminal t:ℝ) ≤ 1 := by
    change Real.exp (-t) * (⌊Real.exp t⌋₊:ℝ) ≤ 1
    rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_one]
    exact Nat.floor_le (Real.exp_pos _).le
  apply le_of_mul_le_mul_left _ (spacing t).property
  refine h₃.trans ?_
  rw [div_mul_eq_mul_div,← mul_div_assoc,one_le_div (by positivity)]
  linarith only [h₁,h₂]

theorem network_room (hp : Parameters α β) (hA : 0 ≤ A)
    (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hσ : 0 < σ) (hδ : ξ < 1/200 * (α/20) * β) :
    ∀ᶠ t : ℝ in atTop,
      let g := reportScale α β
      let a := spacing t
      let s := error ξ t ^ σ
      ∀ d, ∀ z ∈ offsets a (width ξ (2*σ) t) (horizon a s) d,
        reportRadius g 102 A (terminal t) + Change.radius g (terminal t) + 1 ≤ reach t d := by
  have hg := reportScale_bound hp.alpha hp.kappa
  have hx := Mesh.absorb_depth hg zero_lt_one A 1
  have hr := report_negligible hg (half_pos zero_lt_one) hξ hδ (2*σ)
  have h₀ := (zero_lt_one.trans_le (Change.ratio_one (le_refl 102) 0))
  have τ : 0 < 1/(2 * Change.ratio 102 0) / 16000 := by positivity
  filter_upwards [eventually_sizes hξ hξ₁ hσ zero_lt_one le_rfl,
    (Contact.tendsto_width hξ hξ₁ (by positivity : 0 < 2*σ)).eventually_ge_atTop 4096,
    tendsto_terminal.eventually (hp.length.eventually_ge_atTop 8),
    tendsto_terminal.eventually hx,hr.eventually_le_const τ] with t u hm hℓ h₁ h₂
  intro g a s d z hz
  have hM := depth_one hA (reportScale_pos α β (terminal t)) (reportScale_le_one ..)
  have hs : 0 < s := u.positive
  have he : 1 ≤ 16000 / s^2 := by
    rw [one_le_div (by positivity)]
    exact (pow_le_one₀ hs.le (u.fixed.trans u.unit)).trans (by norm_num)
  rw [Real.rpow_one,Real.rpow_one] at h₁
  have h₃ : 16000 / s^2 * g (terminal t) ^ (1/2:ℝ) ≤ 1/(2 * Change.ratio 102 0) := by
    have hs' : error ξ t ^ (2*σ) = s^2 := by
      unfold s
      rw [mul_comm (2:ℝ),Real.rpow_mul (Speed.error_pos ξ t).le,Real.rpow_two]
    rw [hs'] at h₂
    rw [div_mul_eq_mul_div,mul_div_assoc]
    exact (le_div_iff₀' (by norm_num : (0:ℝ) < 16000)).mp h₂
  have h₄ := Change.room (le_refl 102) hM hℓ he (terminal_ratio u hm hz) h₁ h₃
  have h₅ := (Change.reach_lower 0 (Change.support g 102 A (terminal t))).1
  have h₆ := Change.radius_le hM (reportScale_pos ..) (reportScale_le_one ..)
    (by norm_num : (1:ℝ) ≤ 102)
  have h₇ := reach_large hm hz
  unfold Change.support at h₄ h₅
  unfold g at *
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common
