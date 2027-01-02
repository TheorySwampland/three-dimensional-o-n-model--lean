module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Cut.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Cut.Shift
import Mathlib.Tactic.Ring

/-! At the given insertion position the side away from it is
differentiated. In either case the two unvaried values multiply
the same positive sandwich of the Gram variation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam

open Finset Cut WordJet PowerSeries
open scoped Classical

variable {α β κ : Type} [Fintype κ] (u v : Slot α β → Direction)

theorem side_term (W : Wall α β κ) (A P : Program α β) (inside : Bool)
    (G H : Matrix κ κ Direction)
    (hu : ∀ i j, u (.inr (W.key i j)) = G i j)
    (hv : ∀ i j, v (.inr (W.key i j)) = -(G * H * G) i j) :
    side u v W A P inside = term G H
      (fun i => (A.mul (W.inside i)).finish C u)
      (fun j => ((W.outside j).mul P).finish C u)
      (fun i => root u v (A.mul (W.inside i)))
      (fun j => root u v ((W.outside j).mul P)) inside := by
  cases inside with
  | false =>
    simp only [side,term,edge,Bool.false_eq_true,ite_false,contract_eq,
      ← sum_neg_distrib,← sum_add_distrib,hu,hv]
    refine sum_congr rfl fun q _ => ?_
    ring
  | true =>
    simp only [side,term,edge,ite_true,turn,contract_eq,
      ← sum_neg_distrib,← sum_add_distrib,hu,hv]
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [finish_comm u P (W.outside j),finish_comm u (W.inside i) A,root_comm u v (W.inside i) A]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam
end
