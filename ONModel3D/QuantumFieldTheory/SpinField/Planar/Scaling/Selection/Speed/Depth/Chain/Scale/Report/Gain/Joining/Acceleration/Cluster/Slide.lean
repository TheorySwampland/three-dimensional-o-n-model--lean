module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster.Entry

/-! The actual order of inputs in a packet is transported
by the same integer translation. The output agrees both on
the narrower graph space and after enlargement. -/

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

theorem group_slide (z : Site) :
    group g η (h.move m z) q (fun _ => x) =
      displace (h.output_move m z).symm (group g η h q (fun _ => x)) := by
  refine parallel (layout g h) (layout g (h.move m z)) (fun i => offset m H D (site h i) z)
    η g.protect g.small (move_card m z D).symm (h.output_move m z).symm
    (ordered_offset h m z) (h.ordered_zoom F a m z) ?_
    (fun i => entry F u r q m H D (site h i) x)
    (fun i => entry F u r q m H (Register.move m z D) (site (h.move m z) i) x)
    (ordered_entry h hx hx' m z)
  intro i
  change (Register.zoom F a m H D (site h i)).val •
    (r • embed (offset m H D (site h i) z)) +
    Register.origin m H r (Register.move m z D)
      ((h.move m z).enumerate (Fin.cast (move_card m z D).symm i)).val =
      Register.origin m H r D (site h i) + r • embed z
  rw [h.enumerate_move]
  exact origin_offset F a m H r D (h.connected _ (h.enumerate i).property).1 z

theorem merge_slide (z : Site) :
    merge g η (h.move m z) q (fun _ => x) =
      displace (h.output_move m z).symm (merge g η h q (fun _ => x)) := by
  change Bundle.extend F r g.room _ (group g η (h.move m z) q (fun _ => x)) =
    displace _ (Bundle.extend F r g.room _ (group g η h q (fun _ => x)))
  rw [group_slide g η h hx hx',Bundle.displace_extend]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster
end
