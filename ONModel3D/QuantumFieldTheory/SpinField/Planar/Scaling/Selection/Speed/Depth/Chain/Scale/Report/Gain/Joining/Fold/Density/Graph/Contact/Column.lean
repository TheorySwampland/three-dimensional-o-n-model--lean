module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Position
import Mathlib.Tactic.Abel

/-! Keep both orientations of every reference pair. A point normalization affects only the first shell. After cutting at the first wall the reference changes by a difference of partial sums. -/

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

structure Column (J : Type) [CommRing J] where
  ratio : Sphere → J
  point : Sphere → Fin 2 → Space J
  arm : Sphere → Fin 2 → Space J
  pair : Sphere → ℕ → Fin 2 → Fin 2 → Bool → J

abbrev Color (J : Type) := Sphere → Fin 2 → Fin 2 → J

variable (u : Column J) (a : Color J) (g : Sphere) (c d : Fin 2)

def average (n : ℕ) : J :=
  algebraMap ℝ J (1/2) * (u.pair g n d c true + u.pair g n d c false)

def reference (T : ℕ) : J :=
  (if T = 0 then 0 else a g d c) + ∑ n ∈ range T, average u g c d n

def change (T : ℕ) : J :=
  reference u a g c d T - reference u a (F.sink 1 g) c d (T-1)

def column (T : ℕ) : Space J :=
  (∑ n ∈ range T, factor F u.ratio g n • u.arm (F.sink n g) c) -
    ∑ d, reference u a g c d T • u.point g d

theorem column_zero : column F u a g c 0 = 0 := by
  simp [column,reference]

theorem column_step (T : ℕ) :
    column F u a g c (T+1) =
      u.arm g c - (∑ d, change F u a g c d (T+1) • u.point g d) +
      u.ratio g • column F u a (F.sink 1 g) c T +
      ∑ d, reference u a (F.sink 1 g) c d T •
        (u.ratio g • u.point (F.sink 1 g) d - u.point g d) := by
  rw [column,Finset.sum_range_succ',column]
  simp only [factor_first,show factor F u.ratio g 0 = 1 from rfl,one_smul,sink_zero,
    sink_add,Nat.add_comm 1,change,Nat.add_sub_cancel,smul_sub,Finset.smul_sum,sub_smul,
    sum_sub_distrib,smul_smul]
  have h (d : Fin 2) :
      reference u a (F.sink 1 g) c d T * u.ratio g =
        u.ratio g * reference u a (F.sink 1 g) c d T := mul_comm ..
  simp only [h]
  abel

theorem change_first :
    change F u a g c d 1 = a g d c + average u g c d 0 := by
  simp [change,reference]

theorem reference_step (T : ℕ) :
    reference u a g c d (T+1+1) =
      reference u a g c d (T+1) + average u g c d (T+1) := by
  rw [reference,reference,ite_eq_right (Nat.succ_ne_zero _),
    ite_eq_right (Nat.succ_ne_zero _),sum_range_succ,add_assoc]

theorem change_step (T : ℕ) :
    change F u a g c d (T+1+1+1) = change F u a g c d (T+1+1) +
      (average u g c d (T+1+1) - average u (F.sink 1 g) c d (T+1)) := by
  rw [change,change,Nat.add_sub_cancel,Nat.add_sub_cancel,
    reference_step u a g c d (T+1),reference_step u a (F.sink 1 g) c d T]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch
end
