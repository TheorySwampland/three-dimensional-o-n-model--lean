module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster.Parallel

/-! Isolated inputs stay centered and their placement
origin moves. For other inputs the source itself is shifted
by a whole number of child cells. -/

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


def offset (m : ℕ) (H : ℝ) (D : Finset (Finset Site)) (X : Finset Site) (z : Site) :=
  if Isolated m H D X then (0 : Site) else width m • z

theorem source_offset (m : ℕ) (H : ℝ) (D : Finset (Finset Site)) (X : Finset Site) (z : Site) :
    Register.shift (offset m H D X z) (Register.source m H D X) =
      Register.source m H (Register.move m z D) (Register.shift (width m • z) X) := by
  rw [Register.source_move]
  by_cases hi : Isolated m H D X <;>
    simp only [offset,Register.source,hi,ite_true,ite_false,Support.shift_zero]

theorem origin_offset (F : Frame κ) (a m : ℕ) (H r : ℝ) (D : Finset (Finset Site))
    (hX : X.Nonempty) (z : Site) :
    (Register.zoom F a m H D X).val • (r • embed (offset m H D X z)) +
      Register.origin m H r (Register.move m z D) (Register.shift (width m • z) X) =
        Register.origin m H r D X + r • embed z := by
  rw [Register.origin_move _ _ _ _ _ hX]
  by_cases hi : Isolated m H D X
  · rw [offset,ite_eq_left hi,ite_eq_left hi,map_zero,smul_zero,smul_zero,zero_add,add_comm]
  have he : Register.fine m r (width m • z) = r • embed z := by
    simpa only [map_zero,smul_zero,add_zero,Register.fine] using Register.fine_shift m r 0 z
  rw [offset,ite_eq_right hi,ite_eq_right hi,Register.zoom,ite_eq_right hi]
  exact congrArg (· + Register.origin m H r D X) he |>.trans (add_comm _ _)

theorem ordered_offset (m : ℕ) (z : Site) (i : Fin D.card) :
    Register.shift (offset m H D (site h i) z) (Register.source m H D (site h i)) =
      Register.source m H (Register.move m z D) (site (h.move m z) (Fin.cast (move_card m z D).symm i)) := by
  rw [site,site,h.enumerate_move,source_offset]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster
end
