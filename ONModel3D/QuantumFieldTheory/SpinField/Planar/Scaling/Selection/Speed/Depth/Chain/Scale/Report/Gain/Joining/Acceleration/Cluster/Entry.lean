module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster.Offset

/-! The two branches of a source reading transform by
the very same displacement that aligns their placements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster

open Filter
open scoped Topology


open scoped Classical
open Finset
variable {s d y : ℕ} {q C L ε : ℝ}

open Network Network.Flow
open Network.Flow.Slot (Mass Local scale)
open Letter.Period.Magnetic (N)
open Support (Space Fiber)
open Acceleration.Bundle (Pair Activity)
open Register (Packet Geometry Isolated anchor output size width_real)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
variable {κ : Type} {F : Frame κ} {u r H δ : ℝ}
    {a m : ℕ} {X Y : Finset Site} {D : Finset (Finset Site)}

variable (g : Scheme F u r H δ m a) (η : Wide) (h : Packet H D)
open Register (move_card isolated_move)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (displace)
variable {z : Site} {X' Y' : Finset Site}

variable {x : Pair F u r} (hx : x.1 ∈ Bundle.homogeneous F u r (q^2))
    (hx' : x.2 ∈ Bundle.flat Site (Mass F u))
include hx hx'

theorem entry_slide {k : Site} (he : X' = Register.shift (width m • z) X)
    (hk : k = offset m H D X z)
    (hs : Register.shift k (Register.source m H D X) = Register.source m H (Register.move m z D) X') :
    entry F u r q m H (Register.move m z D) X' x = displace hs (entry F u r q m H D X x) := by
  subst X'
  by_cases hi : Isolated m H D X
  · rw [offset,ite_eq_left hi] at hk
    subst k
    rw [entry,entry,dite_eq_left (isolated_move.mpr hi),dite_eq_left hi]
    refine cast_slide _ _ _ (Support.shift_zero {0}) _ _ _ ?_
    change Support.toSingle r (x.2 _) = _
    rw [Support.displace_zero]
    exact congrArg (Support.toSingle r) (hx' _ _)
  rw [offset,ite_eq_right hi] at hk
  subst k
  rw [entry,entry,dite_eq_right (mt isolated_move.mp hi),dite_eq_right hi]
  exact cast_slide _ _ _ rfl _ _ _ (hx (width m • z) X _ rfl)

theorem ordered_entry (m : ℕ) (z : Site) (i : Fin D.card) :
    entry F u r q m H (Register.move m z D)
      (site (h.move m z) (Fin.cast (move_card m z D).symm i)) x =
      displace (ordered_offset h m z i) (entry F u r q m H D (site h i) x) :=
  entry_slide hx hx' (h.enumerate_move m z i) rfl _


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster
end
