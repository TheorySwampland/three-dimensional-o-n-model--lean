module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit.Reduction

/-! After summing the unused letters of a charged packet, only the stopped word and the old locations affect its value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit

open Finset Acceleration Turn Calibration
open Register (Packet)
open Translation.Packet (packets)
open Board (available vacant)
open Roster (Words Ledger rest)
open Circuit.Action (Port Rendered bundle)
open Network Network.Flow
open Letter.Period.Magnetic
open Slot (Mass)
open Support (Space)
open Parent (Length Entries)
open Initial.Place (Invariant)
open Exterior (Reading Separation)
open scoped Classical

variable {m n : ℕ} {H r u δ : ℝ} {B U X Y Z : Finset Site}
    {D : Finset (Finset Site)}
    (hB : B ⊆ Z) (hZ : Z ⊆ X)
    (hd : D ∈ packets H (available H Z B))
    (hd' : D ∈ packets H (available H X B))

set_option maxHeartbeats 1200000
local notation "R₁" => Roster.rest X (fun _ : Unit => Z)
variable {κ C : Type} {F : Frame κ} {η : Wide}
    (g : Cluster.Scheme F u r H δ m n) (l : Length F u r δ)
    {o : F.Tables}
    (old : Words C B → Space F (r*(1/2+δ)) r B)
    (d : Entries C F (r*(1/2+δ)) r) (W : C → Mass F u) (pad : C)
    {Q : Space F (r*(1/2+δ)) r Z →L[ℝ] ℝ}
    {Q' : Space F (r*(1/2+δ)) r Y →L[ℝ] ℝ}
    (hQ : Reading η o Placement.empty Q) (hQ' : Reading η o Placement.empty Q')
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))
    (hx : Rebase.Inside m r δ X Y)
local notation "v₀" => r*(1/2+δ)

variable [Fintype C] (f : Words C Z → ℝ) (hw : ∑ a, W a = Report.vacuum F u η)

include hi hQ hQ' hx hw pad in
theorem restrict :
    (∑ x : Words C X, Q' (Rebase.rise g η hx
        (Board.board g l η (hB.trans hZ) hd' old d W x)) * f (Roster.pull hZ x)) =
      Board.part g l η hB old d W Q f hd := by
  let y (z : Unit → Words C Z) := Q (Board.board g l η hB hd old d W (z ()))
  have he := Action.integrate g l η W (hB.trans hZ) hd' old d pad (see hZ)
    (Rebase.tested g η hx hQ'.tested) (rest_vacant hB hd) hw (fun z => f (z ())) y
    (fun x => trim hB hZ hd hd' g l old d W pad hQ hQ' hi hx x)
  exact he.trans (Fintype.sum_equiv (Equiv.funUnique _ _) _ _ fun _ => rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit
end
