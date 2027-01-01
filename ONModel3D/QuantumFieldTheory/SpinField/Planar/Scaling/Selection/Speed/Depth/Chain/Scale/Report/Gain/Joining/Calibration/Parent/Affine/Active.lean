module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Lookup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Lift

/-! The active inputs rotate and translate under the true packet ordering. -/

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

open Support (Space Fiber)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Cluster (Scheme)
open Precision.Raise (active idle)

variable {κ A : Type} {F : Frame κ} {u r H δ : ℝ} {m n : ℕ}
    {X Y X' Y' B B' : Finset Site} {D E : Finset (Finset Site)}
    {η : Wide} {g : Group3} {z : Site} {β : Group3 →* Equiv.Perm A}
    (s : Scheme F u r H δ m n)
local notation "v" => r*(1/2+δ)
variable (p : Packet H D) (q : Packet H E)
    (hd : Disjoint (Register.support D) B) (he : Disjoint (Register.support E) B')
    (a : A) (hD : Turn.Draw.carry (travel g z) D = E) (hB : B.image (travel g z) = B')
    (x : Record A p B)

theorem occupied (d : Entries A F (r*(1/2+δ)) r) (hu : Uniform β η d) :
    Twin η g (r • embed z) (active s η p d x.1)
      (active s η q d (transfer p q hd he a (β g) hD hB x).1) := by
  have hf : Fits g (r • embed z) (r • embed z) (order p q hD)
      (Precision.Raise.occupied s p) (Precision.Raise.occupied s q) := by
    refine ⟨fun _ => rfl,fun i => ?_⟩
    change (1:ℝ) • (r • embed z) + 0 = Recovery.Letter.Restart.Symmetry.point_linear g.1 0 + r • embed z
    rw [one_smul,add_zero,map_zero,zero_add]
  exact hf.product s.protect (s.room.trans_lt s.small)
    (fun i => d _ (x.1 i)) (fun j => d _ ((transfer p q hd he a (β g) hD hB x).1 j))
    (fun i => hu g z _ _ (site_order p q hD i) _ _ (at_active p q hd he a (β g) hD hB x i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine
end
