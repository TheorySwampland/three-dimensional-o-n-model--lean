module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Path.Meridian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The scalar angle conditions for the same-latitude and leg comparisons
are exactly the chord conditions used in the normal rotation chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence.Path

open Metric Set Real
open Refined.Latitude (belt widths)
open scoped ComplexConjugate


open Aim (mark)
variable {θ d d' φ ψ φ' ψ' p : ℝ}

theorem half_angle (p : ℝ) : 2-2*cos p = (2*sin (p/2))^2 := by
  have h := cos_two_mul (p/2)
  rw [mul_div_cancel₀ _ two_ne_zero] at h
  linarith only [h,sin_sq_add_cos_sq (p/2)]

theorem equal_latitude (d φ ψ : ℝ) :
    gap (mark d φ) (mark d ψ) = (2*(sin d * |sin ((φ-ψ)/2)|))^2 := by
  have he : gap (mark d φ) (mark d ψ) = sin d^2*(2-2*cos (φ-ψ)) := by
    simp only [gap,mark,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,cos_sub]
    linarith only [congrArg (fun t => sin d^2*t) (sin_sq_add_cos_sq φ),
      congrArg (fun t => sin d^2*t) (sin_sq_add_cos_sq ψ)]
  rw [he,half_angle,mul_pow,mul_pow,mul_pow,sq_abs]
  ring

theorem cap (ht : θ ∈ belt) (hd : d ∈ insert θ (Icc 0 (1/100)))
    (hd' : d' ∈ insert θ (Icc 0 (1/100))) :
    Chain (mark d φ) (mark d φ) (mark d' φ') (mark d' φ') :=
  connect ht hd hd' (by simp [gap]) (by norm_num [gap])

theorem join (ht : θ ∈ belt) (hd : d ∈ insert θ (Icc 0 (1/100)))
    (hd' : d' ∈ insert θ (Icc 0 (1/100)))
    (he : sin d * |sin ((φ-ψ)/2)| = sin d' * |sin ((φ'-ψ')/2)|)
    (hl : sin d * |sin ((φ-ψ)/2)| ≤ 1/100) :
    Chain (mark d φ) (mark d ψ) (mark d' φ') (mark d' ψ') := by
  obtain ⟨h₀,hπ,_⟩ := angle_bounds ht hd
  refine connect ht hd hd' (by rw [equal_latitude,equal_latitude,he]) ?_
  rw [equal_latitude]
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi h₀ hπ
  exact pow_le_pow_left₀ (mul_nonneg zero_le_two (mul_nonneg hs (abs_nonneg _)))
    (by linarith only [hl]) 2

theorem leg (hp : p ∈ Icc 0 (1/100)) :
    Chain (mark p φ) (mark 0 0) (mark (p/2) π) (mark (p/2) 0) := by
  have ht : π/2 ∈ belt := ⟨by linarith,by linarith⟩
  have hd : p/2 ∈ Icc 0 (1/100) := ⟨by linarith only [hp.1],by linarith only [hp.2]⟩
  have he : gap (mark p φ) pole = (2*sin (p/2))^2 := by
    rw [show gap (mark p φ) pole = gap pole (mark p φ) by
      rw [gap,gap,norm_sub_rev]; ring,pole_gap]
    exact half_angle p
  refine connect ht (mem_insert_of_mem _ hp) (mem_insert_of_mem _ hd) ?_ ?_
  · rw [equal_latitude,sub_zero,sin_pi_div_two,abs_one,mul_one]
    exact he
  change gap (mark p φ) pole ≤ _
  rw [he]
  apply pow_le_pow_left₀ (mul_nonneg zero_le_two
    (Real.sin_nonneg_of_nonneg_of_le_pi hd.1 (by linarith only [hd.2,pi_gt_three])))
  linarith only [sin_le hd.1,hd.2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence.Path
end
