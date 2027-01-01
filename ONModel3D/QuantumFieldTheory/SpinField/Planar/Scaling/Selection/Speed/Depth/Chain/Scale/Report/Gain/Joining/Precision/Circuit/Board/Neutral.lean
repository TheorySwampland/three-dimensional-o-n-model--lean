module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board.Equate

/-! Read a fixed lattice layout one slot at a time against the untouched exterior and all other slots. -/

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
open Function (update update_self update_of_ne)
open Exterior (Separate)
variable {n : ℕ} {P : Fin n → Finset Site} {L : Layout F u u r r P X}
    (hA : 1 ≤ F.protect) (hu : u < 1/2)
    {T : Space F u r X →L[ℝ] ℝ} (hT : Reading η o O T)
    (hO : Separation F u r X O) (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))

structure Neutral (L : Layout F u u r r P X) : Prop where
  center : ∀ i, L.center i = 0
  scale : ∀ i, L.scale i = ⟨1,one_pos⟩
  inside : ∀ i, P i ⊆ X

namespace Neutral
variable (h : Neutral L) (a : ∀ i, Fiber F u r (P i)) (i : Fin n)
include h

theorem contains (z : Item) :
    z ∈ nodes (L.assemble a).val ↔ ∃ j, z ∈ nodes (a j).val := by
  rw [Turn.assembled]
  refine exists_congr fun j => ?_
  rw [h.center,h.scale,Exterior.act_identity,image_id]

omit h in
theorem void (z : Item) : z ∉ nodes (Support.unit F u r X).val := by
  intro hz
  obtain ⟨j,_⟩ := mem_nodes.mp hz
  exact Fin.elim0 j

def residue (L : Layout F u u r r P X)
    (a : ∀ j, Fiber F u r (P j)) (i : Fin n) :=
  L.assemble (update a i (Support.unit F u r (P i)))

theorem residue_nodes (z : Item) :
    z ∈ nodes (residue L a i).val ↔ ∃ j, j ≠ i ∧ z ∈ nodes (a j).val := by
  rw [residue,h.contains]
  constructor
  · rintro ⟨j,hj⟩
    by_cases hji : j = i
    · subst j
      rw [update_self] at hj
      exact (void z hj).elim
    rw [update_of_ne hji] at hj
    exact ⟨j,hji,hj⟩
  rintro ⟨j,hji,hj⟩
  exact ⟨j,by rw [update_of_ne hji]; exact hj⟩

theorem insert_nodes (b : Fiber F u r (P i)) :
    nodes (L.assemble (update a i b)).val =
      nodes (residue L a i).val ∪ nodes b.val := by
  ext z
  rw [h.contains,mem_union,h.residue_nodes]
  constructor
  · rintro ⟨j,hj⟩
    by_cases hji : j = i
    · subst j
      rw [update_self] at hj
      exact .inr hj
    rw [update_of_ne hji] at hj
    exact .inl ⟨j,hji,hj⟩
  rintro (⟨j,hji,hj⟩|hz)
  · exact ⟨j,by rw [update_of_ne hji]; exact hj⟩
  exact ⟨i,by rw [update_self]; exact hz⟩

theorem pair (j : Fin n) (hj : j ≠ i) : RoomFor r u u u (P i) (P j) X := by
  refine ⟨h.inside i,h.inside j,le_rfl,le_rfl,fun x hx y hy => ?_⟩
  have hh := L.apart i j hj.symm x hx y hy
  simpa only [h.center,h.scale,one_mul,one_smul,add_zero] using hh

include hA hO in
theorem outside :
    Separation F u r (P i) (Flow.join O (residue L a i).val) := by
  refine ⟨hO.join hA (residue L a i),fun x hx j => ?_⟩
  have he : (Flow.join O (residue L a i).val).2 j ∈ nodes (Flow.join O (residue L a i).val) :=
    mem_nodes.mpr ⟨j,rfl⟩
  rw [nodes_join,mem_union,h.residue_nodes] at he
  rcases he with he|⟨k,hki,hk⟩
  · obtain ⟨k,hk⟩ := mem_nodes.mp he
    rw [← hk]
    exact hO.away _ (h.inside i hx) _
  obtain ⟨p,hp⟩ := mem_nodes.mp hk
  rw [← hp]
  exact (h.pair i k hki).exterior (a k) x hx p

end Neutral

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board
end
