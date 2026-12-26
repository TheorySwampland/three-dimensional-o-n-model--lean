module

public import ONModel3D.StatisticalMechanics.Susceptibility.Plate.Band
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Window.Point

/-! Both the origin and the sink remain a macroscopic distance from
every weighted site. Thus one can pay the box density for each of the
two exterior readings before summing the profile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Plate

open Finset
open QuantumFieldTheory.SpinField
open NonGaussian.Bridge.Prediction (Side)
open NonGaussian.Threshold (free_at_chi twoPoint_nonneg)
open NonGaussian.Threshold.Window (pointFactor pointFactor_pos shell_point)
open Planar.IntegerCharge.Growth.Stop (sink depth)

variable {R : ℕ} {x : Site}

theorem G_nonneg (x : Site) : 0 ≤ Mask.G x := twoPoint_nonneg free_at_chi x

theorem X_nonneg (d : ℕ) : 0 ≤ Moment.X d :=
  sum_nonneg fun x _ => G_nonneg x

theorem density_nonneg (R : ℕ) : 0 ≤ Mask.density R :=
  div_nonneg (X_nonneg _) (by positivity)

theorem cost_point (hR : 0 < R) (hx : x ∈ box (2*R)) :
    profile R x * (Mask.G x + Mask.G (x - sink R)) ≤
      profile R x * (2 * pointFactor * Mask.density R) := by
  have hs : Mask.G (x - sink R) ≤ pointFactor * Mask.density R :=
    shell_point free_at_chi hR (norm_sink hx)
  by_cases h : ∃ e : Side, 4 * depth R e x ≤ R
  · obtain ⟨e,he⟩ := h
    have ho : Mask.G x ≤ pointFactor * Mask.density R :=
      shell_point free_at_chi hR (norm_origin he)
    exact mul_le_mul_of_nonneg_left (by linarith only [ho,hs]) (profile_nonneg R x)
  have hz : profile R x = 0 := by
    rw [profile, ite_eq_left hx]
    exact sum_eq_zero fun e _ => ite_eq_right fun he => h ⟨e, he⟩
  rw [hz, zero_mul, zero_mul]

theorem cost (hR : 0 < R) :
    (∑ x ∈ box (2*R), profile R x * (Mask.G x + Mask.G (x - sink R))) ≤
      600 * pointFactor * Mask.density R * (1 + Real.log R) := by
  refine (sum_le_sum fun _ hx => cost_point hR hx).trans ?_
  rw [← sum_mul]
  have hp : 0 ≤ 2 * pointFactor * Mask.density R :=
    mul_nonneg (mul_nonneg zero_le_two pointFactor_pos.le) (density_nonneg _)
  exact (mul_le_mul_of_nonneg_right (profile_mass hR) hp).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Plate
end
