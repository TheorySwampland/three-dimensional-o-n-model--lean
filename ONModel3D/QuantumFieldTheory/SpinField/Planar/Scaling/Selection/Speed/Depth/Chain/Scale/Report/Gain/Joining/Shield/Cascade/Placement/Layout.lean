module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement.Ring
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement.Dilate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Stationary.Inside

/-! Locate every letter of the selected annuli in one stopping antichain. The mesh is common to all observations before the specified number of coarse steps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement

open Critical MeasureTheory
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Reference (Reader)
open Shield.Lattice (axis_dist axis_mul)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (child)
open Stress.Fixed.Gap.Screen.Grid (mem_move_box)
open Letter.Packet.Field.Annulus (region beyond)
open Recovery.Strong.Magnetic (info)
open scoped Classical

local notation "Φ" => Field 2

variable {a r Δ : ℝ} {x : Point 2} {z j : Site} {m u : ℕ}
    {B : Type} [Fintype B] {W : Reader B}
open Frontier.Letter.Physical
open TreeLaw (fixedRows signals first live)
open Experiment.Reading (regroup)
open Thermal.Bond.Single (field)
open Recovery.Strong.Magnetic (info_mono)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Finset

attribute [local instance 2000] indexDecidable stopDecidable

variable {L : Experiment.Layout m} {A : Finset L.Index}
    {I : Type} {s : Spacing} {pos : I → Point 2} {R : I → Spacing}
    {h u₀ : I → ℕ} {z₀ : I → Site}

def mesh (s : Spacing) (m j : ℕ) := s.val * (width m:ℝ)^j

theorem mesh_pos (s : Spacing) (m j : ℕ) : 0 < mesh s m j :=
  mul_pos s.property (pow_pos (Nat.cast_pos.mpr (width_pos _)) _)

structure Layout {m : ℕ} {L : Experiment.Layout m} (A : Finset L.Index)
    (s : Spacing) {I : Type} (pos : I → Point 2) (R : I → Spacing)
    (h u : I → ℕ) (z : I → Site) where
  slot : (Σ i, ↥(shell (u i) (z i))) ↪ ↥A
  present : ∀ i, ∀ w : ↥(shell (u i) (z i)), (h i,w.val) ∈ L.nodes
  placed : ∀ i w, (slot ⟨i,w⟩).val = Sum.inr ⟨(h i,w.val),present i w⟩
  ample : ∀ i, 100 * mesh s m (h i) ≤ (R i).val/10
  round : ∀ i, u i = ⌈((R i).val/10)/mesh s m (h i)⌉₊
  near : ∀ i, dist (Shield.Lattice.axis (mesh s m (h i)) (z i)) (pos i) ≤ mesh s m (h i)

def Layout.only (a : Layout A s pos R h u₀ z₀) (i : I) : Finset L.Index :=
  Finset.univ.image fun w : ↥(shell (u₀ i) (z₀ i)) => (a.slot ⟨i,w⟩).val

theorem Layout.only_le (a : Layout A s pos R h u₀ z₀) (i : I) : a.only i ⊆ A := by
  intro v hv
  obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hv
  exact (a.slot ⟨i,w⟩).property

theorem Layout.located (a : Layout A s pos R h u₀ z₀)
    (i : I) (w : ↥(shell (u₀ i) (z₀ i))) :
    cell (mesh s m (h i)) (pos i) w.val ⊆ region (R i) ∩ beyond 0 ((R i).val/8) :=
  annular (mesh_pos ..) (a.ample i) (a.round i) (a.near i) w.property _
    (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement
end
