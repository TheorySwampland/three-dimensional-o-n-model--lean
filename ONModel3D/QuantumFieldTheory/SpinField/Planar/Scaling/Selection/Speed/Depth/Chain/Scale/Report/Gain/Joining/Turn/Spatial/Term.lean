module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Packet.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Add

/-! The signed paired identity holds term by term, after relabeling both the packet and all of its representatives. -/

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
open Stress.Fixed.Construction.Mesh.Root
open Precision.Count (Connected)
open Recovery.Letter.Restart.Symmetry (site_add)

namespace Draw
variable {d k : ℕ} {ε : ℝ} {p : Marked}
variable (G : Acceleration.Cluster.Scheme F u r H δ m a)
    {x y : Bundle.Pair F u r} (hx : Corresponds η g q x y)

theorem turn_matches (g : Group3) (p : Marked) :
    Draw.Matches m H (rotate g X) d (relabel (site g.1) p) ↔ Draw.Matches m H X d p := by
  rw [Draw.Matches,Draw.Matches,turn_cluster g]
  change _ ∧ output m (transport (site g.1) p.2) = _ ∧ (carry (site g.1) p.1).card = d ↔ _
  rw [output_image (site_index g m),carry_card]
  exact and_congr_right fun _ => and_congr_left fun _ => (rotate_injective g).eq_iff

theorem term_at (h : Packet H D) (v : Mark D) (q : ℝ)
    (hX : output m v = X) (hd : D.card = d) (x : Bundle.Pair F u r) :
    term G η h v q hX hd (fun _ => ((0:ℝ),x)) =
      mergeAt G η h v q hX (fun _ => x) := by
  subst d
  rfl

include hx in
theorem paired_term (h : Packet H D) (v : Mark D) (hX : output m v = X)
    (hY : output m (transport (site g.1) v) = Y)
    (hd : D.card = d) (hd' : (carry (site g.1) D).card = d) :
    Paired η g (term G η h v q hX hd (fun _ => ((0:ℝ),x)))
      (term G η (rotated g h) (transport (site g.1) v) q hY hd' (fun _ => ((0:ℝ),y))) := by
  rw [term_at,term_at G (rotated g h) (transport (site g.1) v) q hY hd' y]
  exact (match_packet hx G h (placementAt G h v hX)
    (placementAt G (rotated g h) (transport (site g.1) v) hY)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)).extend G.room

include hx in
theorem paired_contribution (X : Finset Site) (d : ℕ) (p : Marked) :
    Paired η g (contribution G η q X d p (fun _ => ((0:ℝ),x)))
      (contribution G η q (rotate g X) d (relabel (site g.1) p) (fun _ => ((0:ℝ),y))) := by
  by_cases h : Draw.Matches m H X d p
  · have h' := (turn_matches g p).mpr h
    rw [contribution,contribution,dite_eq_left h,dite_eq_left h']
    exact paired_term G hx h.1.1 p.2 h.2.1 h'.2.1 h.2.2 h'.2.2
  rw [contribution,contribution,dite_eq_right h,dite_eq_right (mt (turn_matches g p).mp h)]
  exact paired_zero

end Draw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
