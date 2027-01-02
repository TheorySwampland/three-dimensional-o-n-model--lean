module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action.Integrate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action.Restrict
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action.Rise

/-! Unobserved ordinary positions produce the same measurement as the restricted graph after rescaling. -/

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

theorem see (hZ : Z ⊆ X) : Ledger X (fun _ : Unit => Z) :=
  ⟨fun _ => hZ,fun i j h => (h (Subsingleton.elim i j)).elim⟩

include hB hd in
theorem rest_vacant : R₁ ⊆ vacant X B D := by
  intro y hy
  obtain ⟨hy,hn⟩ := Roster.mem_rest.mp hy
  exact mem_sdiff.mpr ⟨hy,fun he => hn () ((union_subset hB (Board.active_inside hd)) he)⟩

include hZ in
theorem bundle_less :
    bundle D (vacant X B D) \ ((R₁).image Port.letter) = bundle D (vacant Z B D) := by
  ext p
  cases p with
  | old => simp [bundle]
  | group W => simp [bundle]
  | letter y =>
    have h : y ∈ Z → y ∈ X := fun hy => hZ hy
    simp [bundle,Board.vacant,Roster.mem_rest]
    tauto

include hi hQ hQ' hx in
theorem trim (x : Words C X) :
    Q' (Rebase.rise g η hx (Action.sheet g l η (hB.trans hZ) hd'
      (Action.silenced η ((R₁).image Port.letter)
        (Action.data (hB.trans hZ) old d W x pad)))) =
      Q (Board.board g l η hB hd old d W (Roster.pull hZ x)) := by
  have hY : Separation F (v₀) r Y Placement.empty :=
    ⟨⟨fun {i} => Fin.elim0 i,fun i => Fin.elim0 i⟩,fun _ _ i => Fin.elim0 i⟩
  have hz : Rebase.Inside m r δ Z Y := fun z he => hx z (hZ he)
  have hv := Action.render_sheet g l η (hB.trans hZ) hd'
  have hr := (hv.mute ((R₁).image Port.letter)).rise hx
  rw [bundle_less hZ] at hr
  rw [Rebase.read_empty g η hz hi hQ hQ',
    ← Action.restricted g l η hB hd old d W x pad hZ]
  exact hr.same ((Action.render_sheet g l η hB hd).rise hz) hQ' hY hi _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit
end
