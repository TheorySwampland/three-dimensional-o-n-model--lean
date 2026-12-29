module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Ring.Path
import Mathlib.Tactic.Ring

/-! A paired ring edge closes against marks on one pair of bands and
ordinary neighbours on the other pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Space

open scoped Classical

set_option synthInstance.maxSize 1024

theorem loop_attach {n : ℕ} {T d a : ℕ+} (x : Loop n T d a)
    (p : Bool → Label n T.val d) (y : Bool → Line n T.val a) :
    (∑ i : Loop n T d a, loopEdge x i *
      ((∏ t, retain (p t) (i.1 t)) * (∏ z, openEdge (y z) (i.2 z)))) =
      (∏ t, cover (p t) (x.1 t)) * (∏ z, Space.join (x.2 z) (y z)) := by
  simp only [← attach, ← link, Fintype.prod_sum, Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  simp only [loopEdge, Finset.prod_mul_distrib]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Space
end
