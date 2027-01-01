module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register.Fiber
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register.Size

/-! Choose a separate fine site for each object before testing contact
of its parents. A reflection can exchange the two possible parents of
a short pair. Keeping the site as part of the choice lets the reflection
act on both terms with their original weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Finset
open Precision.Count (Connected)
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos)
open Acceleration
open Acceleration.Register (Packet support size span region)
open scoped Classical

variable {X Y Z : Finset Site} {x y z : Site} {H r u δ : ℝ} {m k n : ℕ}
    {D E : Finset (Finset Site)}


abbrev Mark (D : Finset (Finset Site)) := (X : ↥D) → ↥X.val

def pick (a : Mark D) (X : Finset Site) : Site :=
  if h : X ∈ D then (a ⟨X,h⟩).val else 0

theorem pick_mem (a : Mark D) (hX : X ∈ D) : pick a X ∈ X := by
  rw [pick,dite_eq_left hX]
  exact (a ⟨X,hX⟩).property

theorem possible (h : Packet H D) : Nonempty (Mark D) :=
  ⟨fun X => ⟨_,Register.anchor_mem (h.connected _ X.property).1⟩⟩

def title (m : ℕ) (a : Mark D) (X : Finset Site) : Finset Site :=
  if X.card ≤ 54 then {Block.index 0 m (pick a X)} else X.image (Block.index 0 m)

def output (m : ℕ) (a : Mark D) := D.biUnion (title m a)

def Cluster (m : ℕ) (H : ℝ) (a : Mark D) := Packet H D ∧ Connected H (output m a)

theorem mem_output {a : Mark D} :
    y ∈ output m a ↔ ∃ X ∈ D, y ∈ title m a X := mem_biUnion

theorem subset_output (m : ℕ) (a : Mark D) (hx : X ∈ D) : title m a X ⊆ output m a :=
  fun _ hy => mem_output.mpr ⟨X,hx,hy⟩

theorem title_singleton (m : ℕ) (a : Mark D) (hx : {x} ∈ D) :
    title m a {x} = {Block.index 0 m x} := by
  simp [title,mem_singleton.mp (pick_mem a hx)]

theorem title_nonempty (m : ℕ) (a : Mark D) (hX : X ∈ D) : (title m a X).Nonempty := by
  unfold title
  split
  · exact singleton_nonempty _
  exact (show X.Nonempty from ⟨_,pick_mem a hX⟩).image _

theorem child {a : Mark D} (hX : X ∈ D) (hy : y ∈ title m a X) :
    ∃ x ∈ X, x ∈ Block.tile 0 m y := by
  rw [title] at hy
  split at hy
  · exact ⟨_,pick_mem a hX,Block.mem_tile.mpr (mem_singleton.mp hy).symm⟩
  obtain ⟨x,hx,he⟩ := mem_image.mp hy
  exact ⟨x,hx,Block.mem_tile.mpr he⟩

theorem root {a : Mark D} (hy : y ∈ output m a) :
    ∃ x ∈ support D, x ∈ Block.tile 0 m y := by
  obtain ⟨X,hX,ht⟩ := mem_output.mp hy
  obtain ⟨x,hx,he⟩ := child hX ht
  exact ⟨x,Register.subset_support hX hx,he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
