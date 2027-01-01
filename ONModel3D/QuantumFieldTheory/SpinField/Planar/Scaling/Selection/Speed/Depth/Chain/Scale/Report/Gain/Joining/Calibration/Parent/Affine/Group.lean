module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Background

/-! Apply the unmarked packet comparison before shifting the rotated representatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine
open Finset Network Network.Flow Acceleration
open Turn.Draw (carry_cancel input_injective unmap)
open Register (Packet)
open Precision.Raise (Record lookup word lookup_idle lookup_occupied)
open Recovery.Letter.Restart.Symmetry (Group3 site digit site_add)
open Letter.Period.Magnetic.Packing (Grid)
open Letter.Period.Magnetic.Report (zone)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

open Turn.Draw (Mark Marked transport relabel output)
open Stress.Fixed.Construction.Mesh.Root
open Precision.Lift (marker)

variable {X Y Z : Finset Site} {D E V : Finset (Finset Site)} {g : Group3}
    {m : ℕ} {H : ℝ} {z : Site}
open Support (Space)
open Turn (Corresponds)
variable {κ : Type} {F : Frame κ} {u r δ q : ℝ} {η : Wide} {n : ℕ}
    {x : Bundle.Pair F u r} (s : Cluster.Scheme F u r H δ m n)
    {w : Mark D}

theorem rotated (g : Group3) (h : Packet H D) (v : Mark D) (hx : Background η q x) :
    Turn.Paired η g (Turn.Draw.group s η h v q (fun _ => x))
      (Turn.Draw.group s η (Turn.rotated g h) (transport (site g.1) v) q (fun _ => x)) :=
  Turn.match_packet (hx.symmetric g) s h (Turn.Draw.placement s h v)
    (Turn.Draw.placement s (Turn.rotated g h) (transport (site g.1) v))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem shifted (g : Group3) (z : Site) (h : Packet H D) (v : Mark D)
    (hx : Background η q x) (p : Marked)
    (he : (⟨Register.move m z (Turn.Draw.carry (site g.1) D),Turn.Draw.slide m z (transport (site g.1) v)⟩ :
      Marked) = p) (hp : Packet H p.1) :
    Twin η g (r • embed z) (Turn.Draw.group s η h v q (fun _ => x))
      (Turn.Draw.group s η hp p.2 q (fun _ => x)) := by
  subst p
  have ht := Turn.rotated g h
  change Twin η g _ _ (Turn.Draw.group s η (ht.move m z) (Turn.Draw.slide m z (transport (site g.1) v))
    q (fun _ => x))
  have h₀ := Turn.Draw.group_slide s η ht (transport (site g.1) v) hx.homogeneous hx.flat z
  exact h₀.symm ▸ slide (rotated s g h v hx) (Turn.Draw.output_slide m z _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine
end
