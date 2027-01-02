module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Cell.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Variation.Response
import Mathlib.Tactic.Ring

/-! Expand the covariance in its two formal test factors separately. Scalar covariances use precisely the same finite interpolation as the background energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Far

open Finset PowerSeries WordJet UniqueCFT.Report
open Actual.Ancestor.Marginal.Grade (quotient path weighted_sum coefficientWeight response_link)
open Actual.Update.Power (extract)
open Potential.Variation (connected)
open scoped Classical

variable {Ω : Type} [Fintype Ω] (p : Law Ω) (H G F : Ω → Direction)

def product := quotient p H (G*F) - quotient p H F * quotient p H G

theorem product_swap : product p H G F = product p H F G := by
  rw [product,product,mul_comm G F,mul_comm (quotient p H F)]

private theorem total :
    product p H G F = ∑ x, G x * ((F x - quotient p H F) * coefficientWeight p H x) := by
  rw [product,weighted_sum p H (G*F),weighted_sum p H G,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by rw [Pi.mul_apply]; ring

theorem split (n : ℕ) :
    coeff n (product p H G F) = ∑ i ∈ range (n+1),
      coeff (n-i) (product p H (fun x => C (coeff i (G x))) F) := by
  rw [total,map_sum]
  simp only [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [total,map_sum]
  refine sum_congr rfl fun _ _ => ?_
  rw [coeff_C_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem connected_eq (h : ∀ x, constantCoeff (H x) = 0) (v f : Ω → ℝ) (n : ℕ) :
    coeff n (product p H (fun x => C (v x)) (fun x => C (f x))) =
      ∑ d ∈ range (n+1), extract (n^2) n (fun t => coeff d (connected p (path n H t) v f)) := by
  have hh := (response_link p h (f*v) n).sub
    ((response_link p h f n).mul (response_link p h v n))
  have he : ((fun x => C (v x)) * fun x => C (f x)) = fun x => C ((f*v) x) := by
    funext x
    rw [Pi.mul_apply,Pi.mul_apply,map_mul,mul_comm]
  rw [product,he]
  exact hh.coefficient

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Far
end
