module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Complete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Plane

/-! The literal full-plane step preserves signed covariance at all finite supports. -/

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

include hd hp hv in
theorem plane (hx : Background η q x) (hy : Selected β y)
    (ht : 0 ≤ t) (ht' : t < 1/2)
    (hr : Carrier.Spin.Central m (Gap.Local.border m t) (rule hc))
    (hc' : Carrier.Tier.Respects β K)
    (he : ∀ i w a, (P i w).mass a =
      (rule hc 0 w).mass a + y.edit.change p (inputs l h m d i) w a) :
    Uniform β η (Precision.Circuit.plane s l y p d pad x P q) := by
  have ho := old_rule hr hc' ht ht'
  have ha := corrected l hd hp hy ht ht' ho he
  intro g z X Y hY
  have h₁ : Duo η β g z (linear s l y p d pad x q X) (linear s l y p d pad x q Y) :=
    line l s hd hv hp ho pad hx hy g z X Y hY
  exact h₁.add (complete s pad ha ho l.edge l.small l.lattice hd hv hx hp hY
    (Precision.Circuit.covers m s.nonneg X) (Precision.Circuit.covers m s.nonneg Y))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine
end
