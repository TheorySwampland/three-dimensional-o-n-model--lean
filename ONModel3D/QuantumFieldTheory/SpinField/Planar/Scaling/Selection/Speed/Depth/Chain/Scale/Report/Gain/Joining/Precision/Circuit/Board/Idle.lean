module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board.Replace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Normal

/-! Read the product of independent narrow singleton plates as the original ordinary complement of the current packet. -/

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
variable {H δ : ℝ} {m n : ℕ} {A : Type} [Fintype A]
    {D : Finset (Finset Site)} {U B : Finset Site}
    (g : Scheme F u r H δ m n) (l : Length F u r δ)

local notation "v₀" => r*(1/2+δ)

open Ordinary (plate pointAt)
open Function (update)

variable (B : Finset Site)
    (η : Wide)

theorem tested_idle {T : Space F (r*u) r B →L[ℝ] ℝ} (hT : Tested T) :
    Initial.Separate (fun Y => T ((Raise.ordinary g l.small l.lattice B).product
      η g.protect g.small (fun i => Support.toSingle r (Y i)))) := by
  intro Y i
  let x := fun j => Support.toSingle r (Y j)
  have he (Z : Mass F u) :
      (fun j => Support.toSingle r (update Y i Z j)) = update x i (Support.toSingle r Z) := by
    funext j
    by_cases h : j = i <;> simp [h,x]
  have hs := Turn.tested_slot (Raise.ordinary g l.small l.lattice B) η g.protect g.small hT x i
  obtain ⟨p,hp⟩ := Turn.tested_reindex (Support.single (F := F) (u := u) r)
    Support.measurable_single hs
  refine ⟨p,fun Z => ?_⟩
  simp only [he]
  exact hp Z

theorem place_id (O : Family) : Placement.place 0 ⟨1,one_pos⟩ O = O := by
  refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
  change Placement.shift 0 ((O.2 i).scale ⟨1,one_pos⟩) = _
  rw [Flow.scale_one]
  cases O.2 i <;> simp [Placement.shift]

theorem lineup_eq (Y : Fin B.card → Mass F u) :
    lineup g l B η Y =
      (Raise.ordinary g l.small l.lattice B).product η g.protect g.small
        (fun i => Support.toSingle r (Y i)) := by
  apply N.ext
  intro t
  let T := (N.eval (Fiber F (r*u) r B)).flip t
  have ht : Tested T := ⟨t,fun _ => rfl⟩
  refine Letter.Period.Magnetic.Recovery.Seed.separate_eq η
    (tested_line g l B η ht) (tested_idle g l B η ht) ?_ Y
  intro x
  simp only [lineup,Function.comp_apply,Ordinary.plate_point,Turn.single_point]
  rw [Layout.product_point,Layout.product_point]
  refine congrArg (fun z => T (Support.point η z)) (Subtype.ext (congrArg Placement.stack ?_))
  funext i
  change Placement.place 0 ⟨1,one_pos⟩ (pointAt g l (position B i) (x i)).val = _
  rw [place_id,Ordinary.point_family]
  rfl

omit [Fintype A] in
theorem idle_eq (W : A → Mass F u) (x : Fin B.card → A) :
    Raise.idle g η l.small l.lattice W B x =
      (line g B).product η g.protect (narrow_lt g)
        (fun i => plate g l (position B i) η (W (x i))) :=
  (lineup_eq g l B η (W ∘ x)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board
end
