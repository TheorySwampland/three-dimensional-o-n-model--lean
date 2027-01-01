module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Clear.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Plain

/-! Induct on the marks in an exterior, retaining the half that carries the local word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route.Clear

open Finset Network Network.Flow
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Network.Flow.Room (Ratio Fragment triangle of_fit)
open Network.Flow.Mark (Book)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ : Type} {F : Frame κ} {O Y : Flow.Family} {u : ℝ}
    {g q : Flow.Sphere} {n : ℕ} {a : Fin O.1}


theorem induct (hf : Fit F) (hp : Slot.Placement F (1/3)) (P : Flow.Family → Prop)
    (base : ∀ O, Room.ClearAt F O q → Plain O → P O)
    (step : ∀ (O : Flow.Family) (a : Fin O.1) (g : Flow.Sphere),
      Room.ClearAt F O q → Room.Cut F.protect F.ratio.val O g 0 a →
      P (unmark F.ratio.val F.ratio.property g O) →
      (hit q.1 g = true → ∀ i, P (join (innerPart F.ratio.val g O) ((F.ends.outer i).at F.ends.unit g))) →
      (hit q.1 g = false → ∀ i, P (join (outerPart F.ratio.val F.ratio.property g O)
        ((F.ends.inner i).at F.ends.unit g))) → P O)
    (ho : Room.ClearAt F O q) : P O := by
  suffices ∀ m (W : Flow.Family), count W.2 < m → Room.ClearAt F W q → P W from
    this _ O (Nat.lt_succ_self _) ho
  intro m
  induction m with
  | zero => exact fun _ h => False.elim (Nat.not_lt_zero _ h)
  | succ m ih =>
    intro W hm hw
    rcases Nat.eq_zero_or_pos (count W.2) with hz|hz
    · refine base W hw (fun i => Nat.eq_zero_of_le_zero (le_trans ?_ hz.le))
      exact Finset.single_le_sum (f := fun j => (W.2 j).marks) (fun _ _ => Nat.zero_le _) (mem_univ i)
    obtain ⟨j,s,hc⟩ := choose hf hw hz
    have hk := Nat.le_of_lt_succ hm
    exact step W j s hw hc (ih _ ((Remote.count_drop hc).trans_le hk) (dropped hc hw))
      (fun h i => ih _ ((Remote.count_left hc i).trans_le hk) (left hc hw hf hp h i))
      (fun h i => ih _ ((Remote.count_right hc i).trans_le hk) (right hc hw hf hp h i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route.Clear
end
