module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Part

/-! Transport a singleton child and the actual unmarked component attached to it. -/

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

theorem child_packet (m : ℕ) (g : Group3) (z i : Site) (j : Grid m) :
    Turn.Draw.carry (fine m g z) (Cluster.child i j) =
      Cluster.child (travel g z i) (Recovery.Letter.Restart.Symmetry.digit g.1 m j) := by
  change Turn.Draw.carry _ {{address i j}} = {{address _ _}}
  rw [Turn.Draw.carry,image_singleton,image_singleton,child]

theorem isolated (hx : Background η q x) (hD : Turn.Draw.carry (fine m g z) D = E)
    (hd : Register.Cluster m H D) (he : Register.Cluster m H E)
    (hi : Register.output m D = X) (hj : Register.output m E = Y) (h₁ : Register.size D = 1) :
    Twin η g (r • embed z) (Precision.Raise.part s η q x hd hi)
      (Precision.Raise.part s η q x he hj) := by
  subst E
  obtain ⟨v⟩ := Turn.Draw.possible hd.1
  have ha := (Turn.Draw.lone hd.1 h₁ v).trans hi
  have hb := (Turn.Draw.lone he.1 ((Turn.Draw.carry_size (fine m g z) D).trans h₁)
    (transport (fine m g z) v)).trans hj
  have hc : Turn.Draw.Cluster m H v := ⟨hd.1,by rw [Turn.Draw.lone hd.1 h₁ v]; exact hd.2⟩
  have hc' := (cluster m g z v).mpr hc
  have hh := part s hx hc hc' ha hb
  rwa [Precision.Circuit.part_eq _ _ _ _ _ hd _ hi,Precision.Circuit.part_eq _ _ _ _ _ he _ hj] at hh

theorem unlabelled (hx : Background η q x) (g : Group3) (z i : Site) :
    Twin η g (r • embed z) (∑ j : Grid m, Parent.part s η i j q x)
      (∑ j : Grid m, Parent.part s η (travel g z i) j q x) := by
  refine total (Recovery.Letter.Restart.Symmetry.digit g.1 m) (fun j => isolated s hx (child_packet m g z i j)
    (Parent.packet s i j) (Parent.packet s _ _) _ _ ?_)
  simp [Register.size,Cluster.child]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine
end
