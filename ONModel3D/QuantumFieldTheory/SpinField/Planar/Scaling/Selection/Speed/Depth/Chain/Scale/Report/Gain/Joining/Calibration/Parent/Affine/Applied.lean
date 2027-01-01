module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Isolated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Direct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Applied

/-! Match the actual single-slot applied sum under the old rule. -/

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

include hd hv hk in
theorem old_slot (j : Grid m) (a : A) :
    Twin η g (r • embed z) (old s l η i (zone m t) j d U pad (rule hc 0) a)
      (old s l η (travel g z i) (zone m t) (Recovery.Letter.Restart.Symmetry.digit g.1 m j) d U pad (rule hc 0) (β g a)) := by
  rw [old_applied,old_applied]
  unfold applied
  let j' := Recovery.Letter.Restart.Symmetry.digit g.1 m j
  let p₁ := (Parent.packet s i j).1
  let p₂ := (Parent.packet s (travel g z i) j').1
  have hI : ({i} : Finset Site).image (travel g z) = {travel g z i} := image_singleton ..
  have hJ := child_packet m g z i j
  refine total (transfer p₁ p₂ (child_free (zone m t) _ _) (child_free (zone m t) _ _)
    pad (β g) hJ (shifted_children hI hJ)) (fun v => ?_)
  have he := hk g i (travel g z i) _ _ (read β pad p₁ p₂ hI hJ v (mem_singleton_self i)) a
  rw [he]
  exact (direct s pad l.edge l.small l.lattice hd hv p₁ p₂ hI hJ
    (Cluster.child_output i j).subset (Cluster.child_output _ j').subset v).smul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine
end
