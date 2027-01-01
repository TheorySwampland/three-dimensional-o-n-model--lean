module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Cell.Response

/-! Expand a test with its own formal parameter into fixed real columns before taking the finite quotient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Grade

open Finset PowerSeries WordJet
open UniqueCFT.Report (Law)
open Meet.Taylor (partition response series partition_unit series_coeff)
open scoped Classical

variable {n i j : ℕ} {x y : Pair}
    {Ω : Type} [Fintype Ω] (p : Law Ω)

set_option maxHeartbeats 700000


def coefficientWeight (H : Ω → Direction) (x : Ω) :=
  C (p.mass x) * Shield.tilt (H x) * (mean p (fun w => Shield.tilt (H w)))⁻¹

theorem weighted_sum (H g : Ω → Direction) :
    quotient p H g = ∑ x, g x * coefficientWeight p H x := by
  rw [quotient,mean,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [smul_eq_C_mul,coefficientWeight]
  ring

theorem convolution (H g : Ω → Direction) (n : ℕ) :
    coeff n (quotient p H g) = ∑ r ∈ range (n+1),
      coeff (n-r) (quotient p H (fun x => C (coeff r (g x)))) := by
  rw [weighted_sum,map_sum]
  simp only [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [weighted_sum,map_sum]
  exact sum_congr rfl fun _ _ => (coeff_C_mul ..).symm

theorem first_term {H : Ω → Direction} (h : ∀ x, constantCoeff (H x) = 0) (f : Ω → ℝ) :
    coeff 0 (quotient p H (fun x => C (f x))) = p.mean f := by
  rw [weighted_sum,map_sum,Law.mean]
  have hu := constant_mean p (fun x => Shield.tilt_unit (h x))
  refine sum_congr rfl fun x _ => ?_
  rw [coeff_C_mul,coeff_zero_eq_constantCoeff_apply,coefficientWeight,map_mul,map_mul,
    constantCoeff_C,Shield.tilt_unit (h x),constantCoeff_inv,hu,inv_one,mul_one,mul_one,mul_comm]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Grade
end
