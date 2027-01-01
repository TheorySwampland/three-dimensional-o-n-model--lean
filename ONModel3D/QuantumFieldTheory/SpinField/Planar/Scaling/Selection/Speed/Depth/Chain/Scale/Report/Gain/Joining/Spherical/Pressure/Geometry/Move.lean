module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry.Diameter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry.Output
import Mathlib.Tactic.Linarith

/-! An unchanged component uses its full parent image. A short
isolated graph may instead choose just one of those parents. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry


open Reference Finset Atlas
open scoped Classical

variable {n b : ℕ} {A : ℝ}


variable {ha : 0 ≤ A}

open Translation.Vacuum

variable {u v : Finset (Object (Cell (n*b)))} {s t : Finset (Cell n)}


def active (n : ℕ) (A : ℝ) (ha : 0 ≤ A) :=
  pieces (contact n A ha) univ

def source (n b : ℕ) (A : ℝ) (ha : 0 ≤ A) :=
  Translation.Vacuum.next (graph (close n b A ha)) (blocks (contact (n*b) A ha))
    (active (n*b) A ha)

def Move (hb : 0 < b) (u : Finset (Object (Cell (n*b)))) (s : Finset (Cell n)) : Prop :=
  s = output (Cell.parent hb) u ∨
    ∃ (a : Finset (Cell (n*b))) (i : Cell (n*b)), u = {.inl a} ∧ i ∈ a ∧
      8*a.card ≤ b ∧ s = {Cell.parent hb i}

theorem active_connected : ∀ i ∈ active n A ha, (contact n A ha).Connected i :=
  fun _ hi => (mem_filter.mp hi).2

theorem Move.connected {hb : 0 < b} (hm : Move hb u s)
    (hn : 0 < n) (hb' : 3 ≤ b) (hA : 16 ≤ A) (hu : u ∈ source n b A ha) :
    (contact n A ha).Connected s := by
  rcases hm with rfl|⟨_,_,_,_,_,rfl⟩
  · exact output_connected active_connected (fun _ _ => proximity hn hb')
      (fun _ _ => parent_close (by linarith) hn hb) hu
  exact single _

theorem parent_mem {I J : Type} {w : Finset (Object I)} {x : I}
    (p : I → J) (hx : x ∈ unionChild w) : p x ∈ output p w := by
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨i,hi,mem_image_of_mem _ hx⟩

theorem child_singleton {I : Type} (a : Finset I) : unionChild ({.inl a} : Finset (Object I)) = a := by
  simp only [unionChild,singleton_biUnion,regionOf,region,id_eq]

theorem Move.inside {hb : 0 < b} (hm : Move hb u s) : s ⊆ output (Cell.parent hb) u := by
  rcases hm with rfl|⟨a,i,rfl,hi,_,rfl⟩
  · exact Subset.rfl
  refine singleton_subset_iff.mpr (parent_mem _ ?_)
  rw [child_singleton]
  exact hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry
end
