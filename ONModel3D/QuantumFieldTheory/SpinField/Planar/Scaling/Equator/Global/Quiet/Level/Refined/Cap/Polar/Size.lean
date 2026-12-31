module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Radius.Target
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At fixed latitude and fixed signed offset, the projected polar
disk grows strictly with the width, whereas the chart shrinks.
Consequently the normalized radius is one-to-one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Polar

open Real Set
open Refined.Latitude (belt widths sin_pos_belt widths_pos widths_sin sum_pos)
open Corner.Shape (radius)

variable {θ r d : ℝ} {z : ℝ × ℝ}

def offsets := Icc (-(1:ℝ)/100) (1/100)

def size (z : ℝ × ℝ) (ρ : ℝ) := radius ρ / Level.orbit z

theorem range (hr : r ∈ widths) (hd : d ∈ offsets) : r+d ∈ Icc (2/5:ℝ) (11/5) :=
  ⟨by linarith only [hr.1,hd.1],by linarith only [hr.2,hd.2]⟩

theorem interior (hr : r ∈ widths) (hd : d ∈ offsets) : r+d ∈ Ioo 0 π :=
  ⟨by linarith only [hr.1,hd.1],by linarith only [hr.2,hd.2,pi_gt_three]⟩

theorem nonzero (hr : r ∈ widths) (hd : d ∈ offsets) : cos (r+d) ≠ 0 :=
  (cos_pos_of_mem_Ioo ⟨by linarith only [(interior hr hd).1,pi_pos],
    by linarith only [hr.2,hd.2,pi_gt_three]⟩).ne'

private def numerator (θ d r : ℝ) := tan ((r+d)/2)*(cos r+cos θ)

private theorem positive (ht : θ ∈ belt) (hd : d ∈ offsets) (hr : r ∈ widths) :
    0 < (1 / cos ((r+d)/2)^2 * (1/2))*(cos r+cos θ) + tan ((r+d)/2)*(-sin r) := by
  have hu := interior hr hd
  have hp := cos_pos_of_mem_Ioo
    (show (r+d)/2 ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith only [hu.1,pi_pos],
      by linarith only [hu.2]⟩)
  have he : 0 < cos r+cos θ-sin (r+d)*sin r := by
    have hm := mul_le_mul_of_nonneg_right (sin_le_one (r+d)) (widths_sin hr).le
    linarith only [hr.2,hm,sin_le (widths_pos hr).le,Latitude.cos_lower ht,
      one_sub_sq_div_two_le_cos (x := r),pow_le_pow_left₀ (widths_pos hr).le hr.2.le 2]
  apply (mul_pos_iff_of_pos_right (mul_pos two_pos (sq_pos_of_pos hp))).mp
  rw [tan_eq_sin_div_cos]
  rw [show sin (r+d) = 2*sin ((r+d)/2)*cos ((r+d)/2) by rw [← sin_two_mul,mul_div_cancel₀ _ two_ne_zero]] at he
  convert he using 1
  field_simp
  ring

private theorem strict_numerator (ht : θ ∈ belt) (hd : d ∈ offsets) :
    StrictMonoOn (numerator θ d) widths := by
  have hdv (r : ℝ) (hr : r ∈ widths) :
      HasDerivAt (numerator θ d)
        ((1 / cos ((r+d)/2)^2 * (1/2))*(cos r+cos θ) + tan ((r+d)/2)*(-sin r)) r := by
    have hu := interior hr hd
    exact ((hasDerivAt_tan_of_mem_Ioo
      (show (r+d)/2 ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith only [hu.1,pi_pos],
        by linarith only [hu.2]⟩)).comp r (((hasDerivAt_id' r).add_const d).div_const 2)).mul
        ((hasDerivAt_cos r).add_const (cos θ))
  apply strictMonoOn_of_deriv_pos (convex_Ioo ..) (fun r hr => (hdv r hr).continuousAt.continuousWithinAt)
  intro r hr
  have hw : r ∈ widths := interior_subset hr
  rw [(hdv r hw).deriv]
  exact positive ht hd hw

theorem strict_size (ht : θ ∈ belt) (hd : d ∈ offsets) :
    StrictMonoOn (fun r => size (θ,r) (r+d)) widths := by
  have hp := sin_pos_belt ht
  have he (r : ℝ) (hr : r ∈ widths) : size (θ,r) (r+d) = numerator θ d r / sin θ := by
    have hc := sum_pos ht hr
    change 2*tan ((r+d)/2) / (2*sin θ/(cos r+cos θ)) = _
    unfold numerator
    field_simp
  intro r hr s hs h
  dsimp only
  rw [he r hr,he s hs]
  exact div_lt_div_of_pos_right (strict_numerator ht hd hr hs h) hp

def ratio (θ d r : ℝ) :=
  size (θ,r) (r+d) / Cell.chartRadius (Loop.Ratio.radius (θ,r))

theorem strict (ht : θ ∈ belt) (hd : d ∈ offsets) : StrictMonoOn (ratio θ d) widths := by
  intro r hr s hs h
  have he (t : ℝ) (ht : t ∈ widths) : t ∈ Icc (-(π/2)) (π/2) :=
    ⟨by linarith only [ht.1,pi_pos],by linarith only [ht.2,pi_gt_three]⟩
  have hj := strictMonoOn_sin (he r hr) (he s hs) h
  have hi := div_le_div_of_nonneg_left (sin_pos_belt ht).le (widths_sin hr) hj.le
  have hR : Cell.chartRadius (Loop.Ratio.radius (θ,s)) ≤ Cell.chartRadius (Loop.Ratio.radius (θ,r)) := by
    unfold Cell.chartRadius Loop.Ratio.radius
    dsimp only
    linarith only [hi]
  have hp : 0 < size (θ,r) (r+d) :=
    div_pos (Corner.Shape.radius_pos (interior hr hd)) (orbit_pos ⟨ht,hr⟩)
  have hu := Cell.chart_pos (ratio_mem (z := (θ,s)) ⟨ht,hs⟩)
  exact (div_le_div_of_nonneg_left hp.le hu hR).trans_lt
    (div_lt_div_of_pos_right (strict_size ht hd hr hs h) hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Polar
end
