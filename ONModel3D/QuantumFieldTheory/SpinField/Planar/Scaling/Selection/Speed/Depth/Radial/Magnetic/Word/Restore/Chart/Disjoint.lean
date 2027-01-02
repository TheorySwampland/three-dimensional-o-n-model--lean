module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Chart.Reach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
import Mathlib.Tactic.Linarith

/-! Two annular windows meeting at any field point must be the same insertion at the same depth. -/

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

variable {I : Type} {p : I → Spot} {d : I → ℕ} {m n i₀ : ℕ} {H t : ℝ}

theorem same_site (hw : Wide p) (ht : 100 ≤ t) {x : Point 2} {i j : Position d}
    (hi : x ∈ band p d t i) (hj : x ∈ band p d t j) : i.1 = j.1 := by
  by_contra hn
  have h := radius_triangle (p i.1).x x (p j.1).x
  rw [radius_distance_comm (p i.1).x x] at h
  change radius (x-(p i.1).x) < 10*reach p d t i ∧ _ at hi
  change radius (x-(p j.1).x) < 10*reach p d t j ∧ _ at hj
  linarith! only [hi.1,hj.1,h,hw.centers i.1 j.1 hn,outer_size ht p i,
    outer_size ht p j,(p i.1).start,(p j.1).start]

theorem impossible (u : Spot) (ht : 100 ≤ t) {j k : ℕ} (h : j < k) {R : ℝ}
    (hj : 10 * u.size t j / 8 ≤ R) (hk : R < 10 * u.size t k) : False := by
  have ht' : 4 ≤ t := by linarith only [ht]
  linarith only [hj,hk,shrink u ht h,u.size_pos ht' k]

theorem same (hw : Wide p) (ht : 100 ≤ t) {x : Point 2} {i j : Position d}
    (hi : x ∈ band p d t i) (hj : x ∈ band p d t j) : i = j := by
  obtain ⟨i,k⟩ := i
  obtain ⟨j,l⟩ := j
  have he : i = j := same_site hw ht hi hj
  subst j
  rcases lt_trichotomy k.val l.val with h | h | h
  · exact (impossible (p i) ht (Nat.succ_lt_succ h) hi.2 hj.1).elim
  · rw [Fin.ext h]
  · exact (impossible (p i) ht (Nat.succ_lt_succ h) hj.2 hi.1).elim

theorem near_base (ht : 100 ≤ t) {x : Point 2} {i : Position d} (hi : x ∈ band p d t i) :
    dist x (p i.1).y ≤ (p i.1).R := by
  have h := radius_triangle x (p i.1).x (p i.1).y
  rw [dist_eq_norm]
  refine (Collision.norm_le_radius _).trans ?_
  change radius (x-(p i.1).x) < 10*reach p d t i ∧ _ at hi
  linarith! only [hi.1,h,outer_size ht p i,(p i.1).near,(p i.1).start]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Chart
end
