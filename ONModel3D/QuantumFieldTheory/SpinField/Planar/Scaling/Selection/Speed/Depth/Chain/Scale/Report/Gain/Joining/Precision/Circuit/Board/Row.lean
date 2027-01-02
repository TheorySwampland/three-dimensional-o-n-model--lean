module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board.Neutral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Ordinary.Plate

/-! Bundle the narrow ordinary sites without adding a broad occupied collar to their positions. -/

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

open Function (update update_self update_of_ne)
open Ordinary (plate pointAt)

variable (B : Finset Site)

def position (i : Fin B.card) := (B.equivFin.symm i).val

def line : Layout F (r*u) (r*u) r r (fun i => {position B i}) B where
  center _ := 0
  scale _ := ⟨1,one_pos⟩
  small _ := le_rfl
  period _ := ⟨0,(zpow_zero _).symm⟩
  inside i x hx := by
    obtain rfl := mem_singleton.mp hx
    exact ⟨_,(B.equivFin.symm i).property,by simp [position]⟩
  apart i j hij x hx y hy := by
    obtain rfl := mem_singleton.mp hx
    obtain rfl := mem_singleton.mp hy
    have hn : position B i ≠ position B j :=
      fun he => hij (B.equivFin.symm.injective (Subtype.ext he))
    simp only [one_mul,one_smul,add_zero]
    rw [← smul_sub,norm_smul_of_nonneg g.geometry.step.le,← mul_add]
    exact mul_le_mul_of_nonneg_left ((show u+u ≤ 1 by linarith only [g.small]).trans
      (Start.spacing hn)) g.geometry.step.le

theorem neutral_line : Neutral (line g B) :=
  ⟨fun _ => rfl,fun _ => rfl,fun i => singleton_subset_iff.mpr (B.equivFin.symm i).property⟩

theorem neutral_occupied (hp : Packet H D) : Neutral (Raise.occupied g hp) :=
  ⟨fun _ => rfl,fun _ => rfl,fun i => Register.subset_support (hp.enumerate i).property⟩

include g in
theorem narrow_lt : r*u < 1/2 := (Raise.narrow g).trans_lt (g.room.trans_lt g.small)

def lineup (η : Wide) (Y : Fin B.card → Mass F u) :=
  (line g B).product η g.protect (narrow_lt g)
    (fun i => plate g l (position B i) η (Y i))

theorem tested_line (η : Wide) {T : Space F (r*u) r B →L[ℝ] ℝ} (hT : Tested T) :
    Initial.Separate (fun Y => T (lineup g l B η Y)) := by
  intro Y i
  let x := fun j => plate g l (position B j) η (Y j)
  have he (Z : Mass F u) :
      (fun j => plate g l (position B j) η (update Y i Z j)) =
      update x i (plate g l (position B i) η Z) := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [h,x]
  have hs := Turn.tested_slot (line g B) η g.protect (narrow_lt g) hT x i
  obtain ⟨p,hp⟩ := Ordinary.tested_plate g l (position B i) η hs
  refine ⟨p,fun Z => ?_⟩
  simp only [lineup,he]
  exact hp Z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board
end
