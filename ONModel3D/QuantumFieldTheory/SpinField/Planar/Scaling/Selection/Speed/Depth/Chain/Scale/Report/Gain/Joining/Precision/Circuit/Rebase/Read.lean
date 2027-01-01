module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Rebase.Layout

/-! The same joint measurement survives the one-step change of lattice coordinates, including all atoms of its exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Rebase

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
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Register (fine width_real)
open Report (tile)
open Raise (Covered)
open Turn
open Draw (Marked output)
variable (η : Wide) {p : Marked} {V : Finset (Finset Site)}

variable (hx : Inside m r δ X Y)
    {T : Space F (r*(1/2+δ)) r X →L[ℝ] ℝ} {T' : Space F (r*(1/2+δ)) r Y →L[ℝ] ℝ}
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))
    (hT : Reading η o O T) (hO : Separation F (r*(1/2+δ)) r X O)

theorem tested (h : Tested T') : Tested (T'.comp (rise g η hx)) :=
  Turn.tested_slot _ _ _ _ h _ _

include hT hO hi in
theorem read (hT' : Reading η o (Placement.place 0 (tile F m 0) O) T')
    (hO' : Separation F (v₀) r Y (Placement.place 0 (tile F m 0) O))
    (x : Space F (v₀) r X) :
    T x = T' (rise g η hx x) := by
  refine congrFun (Parent.on_points η hT.tested (tested g η hx hT'.tested) ?_) x
  intro z
  rw [ContinuousLinearMap.comp_apply,rises,hT.point,hT'.point]
  refine hi (0,tile F m 0) _ _ (hO.join g.protect z)
    (hO'.join g.protect ((layout g hx).assemble (fun _ => z))) ?_
  rw [geometry,← Flow.Room.place_join]
  exact (Initial.Place.nodes (0,tile F m 0) _).symm

theorem empty (F : Frame κ) (m : ℕ) :
    Placement.place 0 (tile F m 0) Placement.empty = Placement.empty := by
  refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
  exact Fin.elim0 i

theorem read_empty (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))
    (h : Reading η o Placement.empty T) (h' : Reading η o Placement.empty T')
    (x : Space F (v₀) r X) :
    T x = T' (rise g η hx x) := by
  have ho (U : Finset Site) : Separation F (v₀) r U Placement.empty :=
    ⟨⟨fun {i} => Fin.elim0 i,fun i => Fin.elim0 i⟩,fun _ _ i => Fin.elim0 i⟩
  exact read g η hx hi h (ho X) (by rw [empty]; exact h') (by rw [empty]; exact ho Y) x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Rebase
end
