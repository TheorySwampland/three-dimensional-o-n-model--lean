module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Center.Mean
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Clip.Rate

/-! Exponential spatial budgets absorb every fixed polynomial in the test radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central vary)
open Chain.Scale.Report.Gain.Carrier (Decays)
open scoped Classical

open Meet.Green (discount discount_pos)
open Meet.Reading (positive Hilbert)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (advance)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Actual.Jet (Fields Laws Solvers Engine Stage Tame input following layers factor_pos maximum maximum_pos factor_le)
open Word.Arm (Sampling)
open Real (exp)
open scoped RealInnerProductSpace Topology


namespace Center

open Chain.Scale.Report.Gain.Carrier (canon canon_sum layer_size)
open Chain.Scale.Report.Gain.Carrier.Balance (partialWord partial_expand)
open Chain.Scale.Report.Gain.Carrier.Feedback (expand_one)
open Actual.Reverse (Test Row lift Cost normAt)
open Actual.Jet (Graded canonical)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {s n k a : ℕ} {d D B : ℝ} {q : Letters A}
    (hp : ∀ S x, 0 < entries q S x)

set_option maxHeartbeats 700000


def price (a : ℕ) (d : ℝ) : ℝ := (a.factorial : ℝ) / d^a * exp d

theorem price_pos (a : ℕ) (hd : 0 < d) : 0 < price a d := by
  unfold price
  positivity

theorem absorb (a : ℕ) (hd : 0 < d) (l : ℕ) :
    (1+(l:ℝ))^a ≤ price a d * exp (d*l) := by
  have h := Chain.Scale.Report.Gain.Carrier.polynomial_exp a hd (Nat.cast_nonneg (α := ℝ) l)
  have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos (2*d*l)).le
  rwa [mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one,mul_assoc,← Real.exp_add,
    show -(d*(l:ℝ))+2*d*l = d*l by ring] at h'

theorem weighted (a : ℕ) (hd : 0 < d) {H : Layers A}
    (h : Decays q k d D H) (I : Finset ℕ) :
    ∑ l ∈ I, (1+(l:ℝ))^a * layer_size q k H l ≤ price a d * D := by
  calc
    _ ≤ ∑ l ∈ I, price a d * (exp (d*l)*layer_size q k H l) := by
      refine sum_le_sum fun l _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (absorb a hd l) lpNorm_nonneg
    _ ≤ _ := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ((h.summable.sum_le_tsum _ fun l _ => ?_).trans h.bound)
        (price_pos a hd).le
      exact mul_nonneg (Real.exp_pos _).le lpNorm_nonneg

end Center

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
