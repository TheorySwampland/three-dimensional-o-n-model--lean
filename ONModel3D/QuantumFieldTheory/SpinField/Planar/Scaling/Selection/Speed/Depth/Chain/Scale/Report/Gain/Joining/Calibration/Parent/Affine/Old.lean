module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Applied
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Restore

/-! The reference component and its restored marginal use the same site action. -/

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

open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Slot (Mass Room)
open Gap.Broad (Buffer Solution)
open Gap.Broad.Exchange (Selected)
open Meet.Terminal (rule)
open Symmetry (Fixed move move_based letter_apply)
open Symmetry.Cube (action)

variable {κ A : Type} [Fintype A] {F : Frame κ} {u r H δ γ t C J q : ℝ}
    {η : Wide} {m n : ℕ} {β : Group3 →* Equiv.Perm A}
    (l : Length F u r δ) {h : Room F u η γ} {o : F.Tables} {U : A → Mass F u}
    {K : Reference.Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {b : Buffer F m u (Length.width F δ) t} {y : Solution b h o U hc J C}
    {p : Law A} {d : Entries A F (r*(1/2+δ)) r}
    {P : Site → Word A m → Law A}
open Stress.Fixed.Construction.Mesh.Root (embed)
open Precision.Raise (child_free child_cover)
variable (s : Cluster.Scheme F u r H δ m n)
    (hd : Uniform β η d) (hv : Symmetry.Spatial.Strong β η U)
    (hp : ∀ k a, p.mass (β k a) = p.mass a)
    (hk : Natural β t (fun _ => rule hc 0)) (g : Group3) (z i : Site) (pad : A)
variable {x : Bundle.Pair F u r}

include hd hp in
theorem bare_input : Uniform β η (bare d p) := by
  intro g z X Y e c c' hcc
  have he : (reference p X).mass c = (reference p Y).mass c' := probability hp e hcc
  have hh : Duo η β g z (d X) (d Y) := hd g z X Y e
  rw [bare,bare,he]
  exact (hh.mass e).smul _

include hd hp hv hk in
theorem old_sum (a : A) :
    Twin η g (r • embed z)
      ((∑ j : Grid m, old s l η i (zone m t) j (bare d p) U pad (rule hc 0)) a)
      ((∑ j : Grid m, old s l η (travel g z i) (zone m t) j (bare d p) U pad (rule hc 0)) (β g a)) := by
  rw [Finset.sum_apply,Finset.sum_apply]
  exact total (Recovery.Letter.Restart.Symmetry.digit g.1 m) fun j => old_slot l s (bare_input hd hp) hv hk g z i pad j a

include hd hp hv hk in
theorem restored (hx : Background η q x) (a : A) :
    Twin η g (r • embed z)
      (Parent.ordinary s l η i (zone m t) p d U pad (rule hc 0) x q a)
      (Parent.ordinary s l η (travel g z i) (zone m t) p d U pad (rule hc 0) x q (β g a)) := by
  unfold Parent.ordinary Precision.Lift.restoreSum Precision.Activity.residue
  rw [hp]
  exact ((old_sum l s hd hv hp hk g z i pad a).sub
    ((total (β g) (old_sum l s hd hv hp hk g z i pad)).smul _)).add
      ((unlabelled s hx g z i).smul _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine
end
