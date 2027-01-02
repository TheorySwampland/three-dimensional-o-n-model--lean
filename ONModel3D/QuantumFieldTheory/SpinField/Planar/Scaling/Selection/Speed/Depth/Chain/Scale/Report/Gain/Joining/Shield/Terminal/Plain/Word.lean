module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.Plain.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.Plain.Restrict
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.One

/-! Read every ordinary word through one physical measurement. If there are no earlier stops or touched packets, the set of remaining sites is exactly the initial board. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board

open Network Network.Flow Finset Acceleration Calibration
open Slot (Mass Room)
open Letter.Period.Magnetic
open Initial.Place (Valid Invariant act)
open Initial (Tested)
open Placement (shift center_shift last_shift hole_shift)
open Mark.Tree (nodes mem_nodes nodes_join)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Layout)
open Symmetry.Cube (Away Cover probe)
open Exterior (Reading Separation)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v w r s γ : ℝ} {η : Wide} {o : F.Tables}
    {X Y Z : Finset Site} {O : Family}

set_option maxHeartbeats 900000
open Register (lattice Packet)
open Translation.Packet (packets mem_packets)
open Translation.Vacuum (distant)
open Parent (Length Entries)
open Cluster (Scheme)
variable {H δ : ℝ} {m n : ℕ} {A : Type}
    {D : Finset (Finset Site)} {U B : Finset Site}
    (g : Scheme F u r H δ m n) (l : Length F u r δ)

local notation "v₀" => r*(1/2+δ)

open Roster (Words pull)
open Raise (Touched)


open Translation.Packet (empty_packet)
open Letter.Period.Magnetic.Recovery (reprice)
open Reference
variable [MeasurableSpace A]
    {θ : Wide} {Y₀ : A → Mass F u} {o' : F.Tables} {b : Table.Map F.Tone}
    {ν : Letters A} (hp : 0 < u) (hw : η.val ≤ θ.val)
    (hs : Flow.value F.cost F.period_pos o η.width =
      Flow.value F.cost F.period_pos (F.put o' θ.width b) θ.width)
    (ht : ∀ t : Letter.Pattern A, Letter.Period.Magnetic.Cylinder.read g.protect g.small θ o' b
      (Letter.Period.Magnetic.Cylinder.alphabet g.protect hp g.small θ Y₀ t) = Letter.frequency ν t)
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))

local notation "R" => reprice (F := F) (le_refl u) hw

theorem vacant_all (U : Finset Site) : vacant U ∅ ∅ = U := by
  ext
  simp [mem_unoccupied]

include hs ht hi in
theorem word (T : Space F (r*u) r B →L[ℝ] ℝ) (he : Reading η o Placement.empty T)
    (x : Words A B) :
    T (Raise.idle g η l.small l.lattice (R ∘ Y₀) B
      (x ∘ B.equivFin.symm)) = entries ν B x := by
  have h₀ := read_sites g l hp he hi hw o' b hs (Y₀ ∘ x ∘ B.equivFin.symm)
  exact h₀.trans (ht ⟨B,x⟩)

include hs ht hi in
theorem subword (T : Space F (r*u) r B →L[ℝ] ℝ) (he : Reading η o Placement.empty T)
    (h : B = U) (inc : B ⊆ U) (x : Words A U) :
    T (Raise.idle g η l.small l.lattice (R ∘ Y₀) B
      (Roster.pull inc x ∘ B.equivFin.symm)) = entries ν U x := by
  subst U
  exact word g l hp hw hs ht hi T he x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board
end
