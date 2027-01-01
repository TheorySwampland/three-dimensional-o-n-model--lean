module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Packet.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Product.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Product.Move

/-! Pair registered products before summing over output locations. The two output supports can be chosen independently. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn

open Network Network.Flow
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site point_linear)
open Acceleration
open Calibration.Symmetry
open Support (Space Fiber Layout)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v r s : ℝ} {X Y X' Y' : Finset Site}
    {η θ : Wide} {g : Group3} {n m l : ℕ} {P : Fin n → Finset Site}
    {Q : Fin m → Finset Site} {e : Fin n ≃ Fin m}
open Finset
open Register (Packet Isolated Alone)
open Recovery.Letter.Restart.Symmetry (embed_site point_linear_apply)
open Stress.Fixed.Construction.Mesh.Root (embed)
variable {D E : Finset (Finset Site)} {H δ q : ℝ} {a : ℕ}

theorem match_packet {x y : Bundle.Pair F u r} (hx : Corresponds η g q x y)
    (G : Cluster.Scheme F u r H δ m a) (h : Packet H D)
    (L : Layout F u (r*(1/2+δ)) r r
      (fun i => Register.source m H D (Cluster.site h i)) X)
    (R : Layout F u (r*(1/2+δ)) r r
      (fun i => Register.source m H (packet g D) (Cluster.site (rotated g h) i)) Y)
    (hl : ∀ i, L.center i = Register.origin m H r D (Cluster.site h i))
    (hl' : ∀ i, L.scale i = Register.zoom F a m H D (Cluster.site h i))
    (hr : ∀ i, R.center i =
      Register.origin m H r (packet g D) (Cluster.site (rotated g h) i))
    (hr' : ∀ i, R.scale i =
      Register.zoom F a m H (packet g D) (Cluster.site (rotated g h) i)) :
    Paired η g
      (L.product η G.protect G.small (fun i => Cluster.entry F u r q m H D (Cluster.site h i) x))
      (R.product η G.protect G.small (fun i =>
        Cluster.entry F u r q m H (packet g D) (Cluster.site (rotated g h) i) y)) := by
  have hm : Matches g (order g h) L R := by
    refine ⟨fun i => ?_,fun i => ?_⟩
    · rw [hr',site_order,zoom_rotate,hl']
    rw [hr,site_order,origin_rotate,hl]
  refine hm.product _ _ _ _ fun i => ?_
  rw [site_order]
  exact hx.entry _ _ _ _

theorem merge_packet {x y : Bundle.Pair F u r} (hx : Corresponds η g q x y)
    (G : Cluster.Scheme F u r H δ m a) (h : Packet H D) :
    Paired η g (Cluster.merge G η h q (fun _ => x))
      (Cluster.merge G η (rotated g h) q (fun _ => y)) :=
  (match_packet hx G h (Cluster.layout G h) (Cluster.layout G (rotated g h))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)).extend G.room

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
