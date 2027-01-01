module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster.Slide

/-! Move every mark with the fine packet while using the same
physical input for the translated layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Filter Finset Acceleration
open scoped Classical Topology
open Network Network.Flow
open Acceleration.Support (Space)
open Acceleration.Bundle (Pair)
open Acceleration.Register (Packet size anchor constant)
open Acceleration.Cluster (Scheme Paid entry site overhead overhead_one)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {s d : ℕ} {q C L ε : ℝ}
    {κ : Type} {F : Frame κ} {u r H δ : ℝ}
    {a m : ℕ} {X Y : Finset Site} {D : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (η : Wide) (h : Packet H D)

variable (v : Draw.Mark D)
open Acceleration.Cluster (parallel ordered_offset ordered_entry origin_offset offset)
open Register (move_card)
open Network.Flow.Slot (Mass)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Acceleration.Support (displace)

variable {z : Site} {Y₁ : Finset Site}
    {x : Pair F u r} (hx : x.1 ∈ Bundle.homogeneous F u r (q^2))
    (hx' : x.2 ∈ Bundle.flat Site (Mass F u))

include hx hx'

theorem group_slide (z : Site) :
    group g η (h.move m z) (slide m z v) q (fun _ => x) =
      displace (output_slide m z v).symm (group g η h v q (fun _ => x)) := by
  refine parallel (placement g h v) (placement g (h.move m z) (slide m z v)) (fun i => offset m H D (site h i) z)
    η g.protect g.small (move_card m z D).symm (output_slide m z v).symm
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
    merge g η (h.move m z) (slide m z v) q (fun _ => x) =
      displace (output_slide m z v).symm (merge g η h v q (fun _ => x)) := by
  change Bundle.extend F r g.room _ (group g η (h.move m z) (slide m z v) q (fun _ => x)) =
    displace _ (Bundle.extend F r g.room _ (group g η h v q (fun _ => x)))
  rw [group_slide g η h v hx hx',Bundle.displace_extend]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
