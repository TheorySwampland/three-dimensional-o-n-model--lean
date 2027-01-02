module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Estimate
import Mathlib.Tactic.Ring

/-! Collect the second coordinate of the arm before applying its
projection. This leaves the original first coordinate unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection

open Finset

variable {κ ι : Type} [Fintype κ] [Fintype ι] (P : ι × κ → ℝ) (S : κ × ι → ℝ)

omit [Fintype ι] in
theorem collect (M : κ → κ → ℝ) (a b : ι) :
    (∑ t : κ × κ, M t.1 t.2 * (P (a,t.1) * S (t.2,b))) =
      ∑ d, row P M a d * S (d,b) := by
  rw [Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [row,sum_mul]
  exact sum_congr rfl fun i _ => by ring

theorem entry {M : κ → κ → ℝ} {E : ℝ} (h : Prepared P S M E) (a : ι) (c : κ) :
    |(∑ b, (∑ t : κ × κ, M t.1 t.2 * (P (a,t.1) * S (t.2,b))) * P (b,c)) -
      (∑ d, P (a,d) * M d c)| ≤ E := by
  simp only [collect]
  exact estimate P S h a c

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection
end
