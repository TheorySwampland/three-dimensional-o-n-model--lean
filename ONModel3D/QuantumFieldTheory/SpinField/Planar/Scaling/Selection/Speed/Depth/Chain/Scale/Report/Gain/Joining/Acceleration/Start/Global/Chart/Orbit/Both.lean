module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Orbit.Half
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Orbit.Parity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Orbit.Reindex

/-! Both symmetries hold already at the level of the erased physical measure. The two averages commute because reflection preserves parity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Orbit

open Network Network.Flow
open Filter MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Spherical Spherical.Projection
open Spherical.Atlas (Cell)
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Spherical.Pressure.Convolution.Raw.Surface (erase)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open scoped Classical Topology

variable {κ I Z : Type} {F : Frame κ} {M : Model F} {n : ℕ}
    {η θ a b : Wide} {B : ℝ}
local notation "Y" => Cell n
local notation "V" => Surface.Chart M n
local notation "W" => Surface.State I Z M n
local notation "D" => 1/(n:ℝ)
local notation "U" => Surface.State (Cell n) Unit M n
set_option maxHeartbeats 1600000

open Pressure.Convolution (inventory lift)
open Pressure.Grid.Reading (step_pos)
open Mark (negative)
open Mark.Orbit (polarity)
open Polarity (neg)
open Reflected (reflect)

open Pressure.Grid.Symmetry (polarity_eq polarity_join polarity_square)
open Pressure.Convolution (reversal reversal_project reversal_lift)
open Pressure.Grid.Orbit (mirror mirror_twice mirror_card)
variable {r A : ℝ} {hA : 0 ≤ A} {hn : 0 < n} {hθ : M.loss ≤ θ.val}
    {R S : Rows M n} {T : ℕ → Table.Map (Surface.Chart M n)}

def inside (R : Rows M n) := halfway R (signed R)
def full (R : Rows M n) := halfway (inside R) (mirrored (inside R))

theorem spin_inside (hθ : M.loss ≤ θ.val) (R : Rows M n) (p : Y) (i : ℕ) (x : V) :
    neg (output hθ (inside R) p i x) = parity x • output hθ (inside R) p i x := by
  rw [inside,output_halfway,output_signed,map_smul,map_add,map_smul,Coupling.neg_twice,
    smul_comm (parity x) (2:ℝ)⁻¹,smul_add (parity x),smul_smul (parity x) (parity x),
    show parity x * parity x = 1 from polarity_square x.val,one_smul,add_comm]

theorem spin_full (hθ : M.loss ≤ θ.val) (R : Rows M n) (p : Y) (i : ℕ) (x : V) :
    neg (output hθ (full R) p i x) = parity x • output hθ (full R) p i x := by
  rw [full,output_halfway,output_mirrored,map_smul,map_add,← Reflected.commute,
    spin_inside,spin_inside,parity_reverse,map_smul,← smul_add,smul_comm]

theorem turn_full (hθ : M.loss ≤ θ.val) (R : Rows M n) (p : Y) (i : ℕ) (x : V) :
    reflect (output hθ (full R) p i x) = output hθ (full R) p.mirror i (reverse x) := by
  rw [full,output_halfway,output_halfway,output_mirrored,output_mirrored,
    map_smul,map_add,Reflected.twice,Cell.mirror_mirror,reversed,add_comm]

theorem local_full (u : Localized hθ hn r A hA (full R)) :
    Compatible hθ hn r A hA (full R) where
  permute := u.permute
  separate := u.separate
  spin := by
    intro p i x
    rw [spin_full]
    exact map_smul (lift M (step_pos hn) r) (parity x) _
  turn := by
    intro p i x y he
    rw [turn_full,show reverse x = y from Subtype.ext he]

theorem Arrow.both (u : Arrow η B hθ hn r A hA T R)
    (hs : ∀ j (x : V), T j x = parity x * T j x)
    (ht : ∀ j (x y : V), x.val.mirror = y.val → T j x = T j y) :
    Arrow η B hθ hn r A hA T (full R) := by
  have v := u.midpoint (u.with_sign hs)
  exact v.midpoint (v.with_mirror ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Orbit
end
