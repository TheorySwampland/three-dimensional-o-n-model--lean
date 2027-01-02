module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Choose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Apart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Chart.Common
import Mathlib.Tactic.Linarith

/-! The reference center can be rounded once at the top level. All smaller windows, including their sensor margins, then fit in a common chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Finset Filter
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Chain.Scale.Report.Gain.Joining.Shield.Lattice (axis)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Network.Volume (diameter size_le)
open scoped Classical Topology

variable {I : Type} {p : I → Spot} {d : I → ℕ} {m n : ℕ} {H t : ℝ}
open Chain.Scale.Report.Gain.Joining.Shield.Lattice (MeshScale)
open Chain.Scale.Report.Gain.Joining.Division (center)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable [Fintype I] (c : Chart m n H t p d)

namespace Chart

variable {k i₀ R : ℕ} {X : Point 2} {i : Position d}

def Covers (b : Site) :=
  ∀ i : Position d, ∀ x : Point 2, dist (p i.1).x x ≤ 5*reach p d t i →
    dist (axis (c.a c.top) b) x ≤ 2*c.a c.top

theorem covers [Nonempty I] (ht : 100 ≤ t) : ∃ b, c.Covers b := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨b,hb⟩ := Recovery.Separation.Grid.center ⟨c.a c.top,c.positive _⟩ (p i).y
  change dist (p i).y (axis (c.a c.top) b) ≤ c.a c.top at hb
  rw [dist_comm] at hb
  refine ⟨b,fun j x hx => ?_⟩
  have hd : dist (p i).y (p j.1).y ≤ diameterAt p := by
    rw [dist_eq_norm]
    exact (Collision.norm_le_radius _).trans (Network.Volume.distance_le
      (fun j => (p j).y) (fun j => (p j).R) i j.1)
  have hr : (p j.1).R ≤ diameterAt p := size_le
    (fun a => (p a).y) (fun a => (p a).R) j.1
  have he : 8*dist (p j.1).y (p j.1).x ≤ (p j.1).R := by
    rw [dist_comm,dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left (Collision.norm_le_radius _) (by norm_num)).trans (p j.1).near
  linarith only [c.low,hr,outer_size ht p j,hd,hb,he,hx,(p j.1).start,
    dist_triangle (axis (c.a c.top) b) (p i).y x,
    dist_triangle (p i).y (p j.1).y x,dist_triangle (p j.1).y (p j.1).x x]

theorem fraction (hH : 100 ≤ H) (ht : 100 ≤ t) (i : Position d) :
    c.a (c.depth i) ≤ (1/4)*c.a c.top := by
  have hr : (p i.1).R ≤ diameterAt p := size_le
    (fun a => (p a).y) (fun a => (p a).R) i.1
  linarith only [c.positive (c.depth i),c.ample hH i,outer_size ht p i,hr,c.low]

theorem local_scale (hH : 100 ≤ H) (ht : 100 ≤ t) (i : Position d) (k i₀ : ℕ) :
    (ruler m n k i₀).side (rawLevel k i₀ (c.depth i)) ≤
      (1/4)*(ruler m n k i₀).side (rawLevel k i₀ c.top) := by
  rw [c.at_raw_level,c.at_raw_level]
  exact c.fraction hH ht i

theorem raw_le (hm : 0 < m) (hH : 100 ≤ H) (ht : 100 ≤ t) (i : Position d) (k i₀ : ℕ) :
    rawLevel k i₀ (c.depth i) ≤ rawLevel k i₀ c.top := by
  have he := c.depth_bound hm hH ht i
  unfold rawLevel
  omega

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
