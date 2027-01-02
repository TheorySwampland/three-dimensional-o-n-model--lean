module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Column
import Mathlib.Tactic.Abel

/-! A finite prefix is the sum of the rooted shell readings after subtracting both directed reference pairs. Only one initial normalization term remains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch

open Finset Network Network.Flow
open Flow.Mark (Space Book)
open Flow.Mark.Book (sphere)
open Reconcile.Dynamic (packet erase)
open scoped Matrix Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    (F : Frame κ)

variable (u : Column J) (a : Color J) (g : Sphere) (c : Fin 2)

def spoke (n : ℕ) : Space J :=
  factor F u.ratio g n • u.arm (F.sink n g) c -
    ∑ d, average u g c d n • u.point g d

theorem expand (T : ℕ) :
    column F u a g c T =
      (∑ n ∈ range T, spoke F u g c n) -
        ∑ d, (if T = 0 then 0 else a g d c) • u.point g d := by
  simp only [column,reference,add_smul,sum_smul,sum_add_distrib,spoke,sum_sub_distrib]
  rw [sum_comm (s := range T) (t := univ)]
  abel

theorem diff (T n : ℕ) (hT : 0 < T) :
    column F u a g c (T+n) - column F u a g c T =
      ∑ j ∈ range n, spoke F u g c (T+j) := by
  simp only [expand,ite_eq_right hT.ne',ite_eq_right (show T+n ≠ 0 by omega),sum_range_add]
  abel

theorem increment (T n : ℕ) (d : Fin 2) :
    change F u a g c d (T+1+1+n) - change F u a g c d (T+1+1) =
      ∑ j ∈ range n, (average u g c d (T+1+1+j) -
        average u (F.sink 1 g) c d (T+1+j)) := by
  induction n with
  | zero => rw [add_zero,sum_range_zero,sub_self]
  | succ n ih =>
    rw [sum_range_succ,← ih,← add_assoc (T+1+1) n,
      show T+1+1+n = T+n+1+1 by omega,change_step,
      show T+1+n = T+n+1 by omega]
    abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch
end
