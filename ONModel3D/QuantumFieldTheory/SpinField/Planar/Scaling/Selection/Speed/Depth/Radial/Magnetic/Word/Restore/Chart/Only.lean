module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Chart.Slot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A common extra depth clusters each individual annulus and pays for its ancestors uniformly, irrespective of the spacing and label. -/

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
variable {C} (h : C.Present i₀ L)

open Ancestor (names)

theorem one_cluster (hH : 100 ≤ H) (hw : Wide p) (ht : 100 ≤ t) (i : Position d)
    {N : ℕ} (hN : 20*(H*width m) ≤ (width m:ℝ)^N) :
    Cluster L 0 0 ((layout h hH hw ht).only i) (C.level i₀ i+1+N) := by
  refine cluster (spacing m n i₀)
    (fun _ hx => (one_position h hx).1.le.trans (Nat.le_add_right ..)) ?_
  intro x hx y hy
  have he : scale (spacing m n i₀) m (C.level i₀ i+1+N) =
      C.a (C.depth i) * (width m:ℝ)^N := by
    rw [scale,pow_add,← mul_assoc,← C.active_scale i₀ i]
    rfl
  rw [he]
  let u := coordinate (spacing m n i₀) L
  have h₁ : dist (u x) (label p d i) ≤ 10*reach p d t i := (one_position h hx).2
  have h₂ : dist (u y) (label p d i) ≤ 10*reach p d t i := (one_position h hy).2
  rw [dist_comm (u y)] at h₂
  change dist (u x) (u y) ≤ _
  linarith only [h₁,h₂,dist_triangle (u x) (label p d i) (u y),C.upper i,
    mul_le_mul_of_nonneg_left hN (C.positive (C.depth i)).le]

theorem single_price (hm : 0 < m) (H : ℝ) :
    ∃ K ≥ (1:ℝ), ∀ {I : Type} [Fintype I] {p : I → Spot} {d : I → ℕ} {n : ℕ}
      {t : ℝ} {C : Chart m n H t p d} {i₀ : ℕ} {L : Layout m} (h : C.Present i₀ L)
      (hH : 100 ≤ H) (hw : Wide p) (ht : 100 ≤ t) (i : Position d),
      ∃ l ≥ 1, Cluster L 0 0 ((layout h hH hw ht).only i) l ∧
        ((names L 0 l ((layout h hH hw ht).only i)).card:ℝ) ≤ K := by
  have hr : 1 < (width m:ℝ) := by exact_mod_cast (show 1 < width m by unfold width; omega)
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (20*(H*width m)) hr
  refine ⟨((capacity m H * (N+1) + 1:ℕ):ℝ),Nat.one_le_cast.mpr (Nat.succ_pos _),?_⟩
  intro I _ p d n t C i₀ L h hH hw ht i
  refine ⟨C.level i₀ i+1+N,by omega,one_cluster h hH hw ht i hN.le,Nat.cast_le.mpr ?_⟩
  exact (names_size (N := N) (b := C.level i₀ i + 1) (fun _ hx => (one_position h hx).1)).trans
    ((Nat.mul_le_mul_right _ (one_card h hH hw ht i)).trans (Nat.le_succ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Chart
end
