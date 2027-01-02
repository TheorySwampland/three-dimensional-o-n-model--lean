module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Chart.Ready
import Mathlib.Tactic.Linarith

/-! Record the actual level and location of every shell letter, and identify the physical annulus containing its full descendant cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Chart

open Finset Filter Critical
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Network.Diagram (radius_triangle radius_distance_comm)
open Chain.Scale.Report.Gain.Joining
open Shield.Lattice (axis axis_dist)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical
open Shield.Cascade
open Shield.Cascade.Placement (mesh shell)
open Shield.Frontier.Letter.Physical
open Shield.Zoom (Cluster)
open Shield.Lattice (Regular point size)
open Experiment (Layout)
attribute [local instance 2000] indexDecidable stopDecidable

variable {I : Type} {p : I → Spot} {d : I → ℕ} {m n i₀ : ℕ} {H t : ℝ}
variable [Fintype I] (C : Chart m n H t p d)
variable {L : Layout m} {A : Finset L.Index}

abbrev Letter := Σ i : Position d, ↥(shell (C.u i) (C.z i))

def Present (i₀ : ℕ) (L : Layout m) : Prop :=
  ∀ v : C.Letter, (C.level i₀ v.1,v.2.val) ∈ L.nodes

variable {C} (h : C.Present i₀ L)

def node (v : C.Letter) : L.Index :=
  Sum.inr ⟨(C.level i₀ v.1,v.2.val),h v⟩

def support : Finset L.Index := univ.image (node h)

theorem member (v : C.Letter) : node h v ∈ support h := mem_image_of_mem _ (mem_univ _)

theorem node_only : ∀ x ∈ support h, ∃ z, x = Sum.inr z := by
  intro x hx
  obtain ⟨v,_,rfl⟩ := mem_image.mp hx
  exact ⟨_,rfl⟩

theorem position (v : C.Letter) :
    coordinate (spacing m n i₀) L (node h v) = axis (C.a (C.depth v.1)) v.2.val := by
  change axis (scale (spacing m n i₀) m (C.level i₀ v.1+1)) v.2.val = _
  rw [C.active_scale]

theorem ample (C : Chart m n H t p d) (hH : 100 ≤ H) (i : Position d) :
    100*C.a (C.depth i) ≤ reach p d t i :=
  (mul_le_mul_of_nonneg_right hH (C.positive _).le).trans (C.lower i)

theorem cell_band (hH : 100 ≤ H) (ht : 100 ≤ t) (v : C.Letter) {x : Point 2}
    (hx : dist x (coordinate (spacing m n i₀) L (node h v)) ≤
      scale (spacing m n i₀) m (L.level (node h v))/2) :
    x ∈ band p d t v.1 := by
  change dist x _ ≤ scale _ m (C.level i₀ v.1 + 1)/2 at hx
  rw [position,C.active_scale] at hx
  have hd : x - label p d v.1 ∈ Placement.cell (C.a (C.depth v.1)) (label p d v.1) v.2.val := by
    rw [Placement.cell,Set.mem_ofPred_eq,sub_add_cancel]
    exact hx
  have hh := Placement.annular (C.positive _) (C.ample hH _) (C.round v.1)
    (C.near v.1) v.2.property (sizeAt p d ht v.1) rfl hd
  have hh' : 10 * reach p d t v.1 / 8 ≤ radius (x-label p d v.1-0) := hh.2
  rw [sub_zero] at hh'
  exact ⟨hh.1,hh'⟩

theorem center_band (hH : 100 ≤ H) (ht : 100 ≤ t) (v : C.Letter) :
    coordinate (spacing m n i₀) L (node h v) ∈ band p d t v.1 :=
  cell_band h hH ht v (by rw [dist_self]; exact half_pos (scale_pos ..) |>.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Chart
end
