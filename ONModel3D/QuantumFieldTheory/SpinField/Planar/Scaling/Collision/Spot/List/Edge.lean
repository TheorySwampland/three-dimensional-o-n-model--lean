module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.List.Basic

/-! Removing a pair from a separated list preserves separation. In
the comparison with a designated direct edge the error keeps the full
value of every surviving word. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot

open Filter QFTInfra.Foundation
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {P N : List (Point 2)} {a b : Point 2}

theorem list_remove (h : Input ν S z μ Δ) (hi : ((a::P) ++ N).Nodup) :
    list ν z (a::P) N ≤ ∑ j : Fin N.length,
      list ν z [a] [N.get j] * list ν z P (N.eraseIdx j.val) := by
  refine le_of_tendsto_of_tendsto (tendsto_approximate h hi)
    (tendsto_finsetSum _ fun j _ => (tendsto_approximate h
      (nodup_pair hi List.mem_cons_self (N.get_mem j))).mul
        (tendsto_approximate h (P := P) (N := N.eraseIdx j.val)
          (hi.sublist (((List.Sublist.refl _).cons _).append (N.eraseIdx_sublist _))))) ?_
  exact Eventually.of_forall fun k => (approximate_result h k).remove a P N

theorem list_edge (h : Input ν S z μ Δ) (hi : ((a::P) ++ b::N).Nodup) :
    |list ν z (a::P) (b::N) - list ν z [a] [b] * list ν z P N| ≤
      ∑ j : Fin P.length, list ν z [P.get j] [b] * list ν z (a::P.eraseIdx j.val) N := by
  have hp : (P ++ N).Nodup :=
    hi.sublist (((List.Sublist.refl _).cons _).append ((List.Sublist.refl _).cons _))
  have hab := nodup_pair hi List.mem_cons_self List.mem_cons_self
  have hj (j : Fin P.length) : ([P.get j] ++ [b]).Nodup :=
    nodup_pair hi (List.mem_cons_of_mem _ (P.get_mem j)) List.mem_cons_self
  have hm (j : Fin P.length) : ((a :: P.eraseIdx j.val) ++ N).Nodup :=
    hi.sublist (((P.eraseIdx_sublist _).cons_cons a).append ((List.Sublist.refl _).cons _))
  refine le_of_tendsto_of_tendsto
    ((tendsto_approximate h hi).sub ((tendsto_approximate h hab).mul
      (tendsto_approximate h hp))).abs
    (tendsto_finsetSum _ fun j _ => (tendsto_approximate h (hj j)).mul
      (tendsto_approximate h (hm j))) ?_
  exact Eventually.of_forall fun k => (approximate_result h k).edge a b P N

theorem list_edge_table (h : Input ν S z μ Δ) (hi : ((a::P) ++ b::N).Nodup) :
    Top.Edge (fun p n => (list ν z p n : ℂ)) a b P N := by
  simpa only [Top.Edge,Removal.mark,Complex.ofReal_re] using list_edge h hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot
