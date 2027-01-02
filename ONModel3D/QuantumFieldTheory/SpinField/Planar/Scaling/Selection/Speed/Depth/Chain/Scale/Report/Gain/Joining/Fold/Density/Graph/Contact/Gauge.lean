module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Scalar
import Mathlib.Tactic.Abel

/-! A change of point normalization acts only on the zero shell. It subtracts a point mode on the template side and a discrete difference on the two-color side. -/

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

variable (u : Column J) (a : Sphere → J) (g : Sphere) (c d : Fin 2)

def diagonal (a : Sphere → J) : Color J :=
  fun g d c => if d = c then a g else 0

theorem reference_bias (T : ℕ) :
    reference u (diagonal a) g c d (T+1) =
      reference u 0 g c d (T+1) + diagonal a g d c := by
  rw [reference,reference,ite_eq_right (Nat.succ_ne_zero _),ite_eq_right (Nat.succ_ne_zero _)]
  simp only [Pi.zero_apply,zero_add]
  exact add_comm _ _

theorem change_bias (T : ℕ) :
    change F u (diagonal a) g c d (T+1+1) = change F u 0 g c d (T+1+1) +
      (diagonal a g d c - diagonal a (F.sink 1 g) d c) := by
  rw [change,change,Nat.add_sub_cancel,reference_bias,reference_bias]
  abel

theorem column_bias (T : ℕ) :
    column F u (diagonal a) g c (T+1) =
      column F u 0 g c (T+1) - a g • u.point g c := by
  have he : ∑ d, diagonal a g d c • u.point g d = a g • u.point g c := by
    simp [diagonal,ite_smul]
  simp only [column,reference_bias,add_smul,sum_add_distrib,he]
  abel

variable (b : Book κ) (L : Space J →ₗ[J] J)

def point (d : Fin 2) (i : κ) : J := rear b L g i (u.point g d)

theorem input_bias (T : ℕ) :
    input F b L u (diagonal a) g c (T+1) =
      input F b L u 0 g c (T+1) - a g • point u g b L c := by
  funext i
  rw [input,column_bias,map_sub,map_smul]
  rfl

open Joint.Density.Color (pair Scalar)
variable [Fintype κ] (N : Tuning κ)

theorem normalize (T : ℕ)
    (hp : Scalar N.normal (point u g b L))
    (hi : Scalar N.normal (fun c => input F b L u 0 g c (T+1)))
    (hu : IsUnit (pair N.normal (point u g b L) 0 0)) :
    ∃ δ : J, ∀ c, Joint.Density.Block.lower J N.normal *ᵥ
      input F b L u (diagonal (fun _ => δ)) g c (T+1) = 0 := by
  obtain ⟨δ,hδ⟩ := Joint.Density.Color.proportional hp hi hu
  refine ⟨δ,fun c => ?_⟩
  rw [input_bias,Matrix.mulVec_sub,Matrix.mulVec_smul,hδ c,sub_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch
end
