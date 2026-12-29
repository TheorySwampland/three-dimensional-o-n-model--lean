module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Same.Circle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! A change of variable from the joining point to the near endpoint
expresses the middle arc in terms of two cuts of a single circle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Relative

open MeasureTheory Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Radial (bend cut)
open Shoulder (rise)

variable {S : Finset Sweep.Site → ℝ} {p : ℝ → ℝ} {M t r d : ℝ}

private theorem middle (hd : 0 ≤ d) (hp : IntegrableOn p (Icc 0 (2*d))) :
    (∫ θ in (0:ℝ)..d, sin θ * p (2*d-θ)) =
      bend p (2*d) - 2*cos d * bend p d - (∫ θ in (0:ℝ)..d, sin θ * p θ) := by
  have hd' : d ≤ 2*d := by linarith only [hd]
  have hi : IntegrableOn (fun θ => sin (2*d-θ)*p θ) (Icc 0 (2*d)) :=
    hp.continuousOn_mul (by fun_prop) isCompact_Icc
  have hl := (intervalIntegrable_iff_integrableOn_Icc_of_le hd).mpr
    (hi.mono_set (Icc_subset_Icc_right hd'))
  have hr := (intervalIntegrable_iff_integrableOn_Icc_of_le hd').mpr
    (hi.mono_set (Icc_subset_Icc_left hd))
  have hp' := hp.mono_set (Icc_subset_Icc_right hd')
  have hb : IntervalIntegrable (fun θ => sin (d-θ)*p θ) volume 0 d :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hd).mpr
      (hp'.continuousOn_mul (by fun_prop) isCompact_Icc)
  have he := intervalIntegral.integral_comp_sub_left (a := 0) (b := d)
    (fun θ => sin (2*d-θ) * p θ) (2*d)
  simp only [sub_sub_cancel,sub_zero,show 2*d-d = d by ring] at he
  have hh : (∫ θ in (0:ℝ)..d, sin (2*d-θ)*p θ) =
      2*cos d * bend p d + (∫ θ in (0:ℝ)..d, sin θ * p θ) := by
    rw [bend,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add
      (hb.const_mul _) (sine_integrable hd hp')]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    rw [show 2*d-x = d+(d-x) by ring,sin_add]
    conv_rhs =>
      rhs
      lhs
      rw [show x = d-(d-x) by ring,sin_sub]
    ring
  rw [he,bend,← intervalIntegral.integral_add_adjacent_intervals hl hr,hh]
  ring

private theorem moment (S : Finset Sweep.Site → ℝ) (r : ℝ) (hd : 0 ≤ d)
    (hp : IntegrableOn p (Icc 0 d)) :
    clip S r d p = r^2 * ((1-cos d)*rootMean S r -
      ∫ θ in (0:ℝ)..d, sin θ * p θ) := by
  unfold clip
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_sub (continuous_sin.intervalIntegrable _ _ |>.mul_const _)
    (sine_integrable hd hp),intervalIntegral.integral_mul_const,integral_sin,cos_zero]
  ring

theorem cap_moment (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (hr : 0 < r) (hd : 0 < d) (hu : 4*d ≤ 1/2) :
    Same.cap S r r (2*d) (2*d) d =
      (1-cos d) * (r*(2*r*rootMean S r - stripCeiling S)) -
        r*cut S r (4*d) (2*d) + 2*cos d*(r*cut S r (4*d) d) - single S r (4*d) d := by
  let p := Radial.Arc.p S r (4*d)
  have ht := Same.circle hf hr (mul_pos zero_lt_two hd) (mul_pos zero_lt_two hd)
    (by linarith only [hu])
  have hv : ∀ θ ∈ Icc 0 d, Same.reading S r r (2*d) (2*d) (rise r θ) = p (2*d-θ) := by
    intro θ hθ
    have h := ht.arc θ ⟨hθ.1,by linarith only [hd,hθ.2]⟩
    rw [show 2*d+2*d = 4*d by ring] at h
    rw [h]
    have h₁ := Radial.arc_reflect hf hr (L := 4*d) ⟨by linarith only [hd],hu⟩ (2*d+θ)
      ⟨by linarith only [hd,hθ.1],by linarith only [hd,hθ.2]⟩
    rw [show 4*d-(2*d+θ) = 2*d-θ by ring] at h₁
    exact h₁.symm
  have hp : IntegrableOn p (Icc 0 (2*d)) :=
    (Radial.Arc.integrable hs r (4*d)).mono_set
      (Icc_subset_Icc_right (by linarith only [hd]))
  have he : (∫ θ in (0:ℝ)..d, sin θ * Same.reading S r r (2*d) (2*d) (rise r θ)) =
      ∫ θ in (0:ℝ)..d, sin θ * p (2*d-θ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hd.le]
    intro θ hθ
    exact congrArg (sin θ * ·) (hv θ hθ)
  change clip S r d (fun θ => Same.reading S r r (2*d) (2*d) (rise r θ)) =
    _ - clip S r d p
  rw [moment _ _ hd.le (Same.arc_integrable hs _ _ _ _ _),he,middle hd.le hp,
    moment _ _ hd.le (hp.mono_set (Icc_subset_Icc_right (by linarith only [hd])))]
  unfold cut Radial.split p
  rw [sin_two_mul,cos_two_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Relative
end
