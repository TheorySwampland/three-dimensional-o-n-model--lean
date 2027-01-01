module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Volume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Every query has complete mother labels on its local window. A raw
spin in the exterior collar cannot belong to any of the same tiles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset StatisticalMechanics
open Experiment (Layout)
open Layer (Issue)
open Layer.Issue (source)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

variable {m n ℓ N R : ℕ} {L : Layout m}
    {i j : L.Index} {a b : ℕ}

open Stress.Fixed.Gap.Screen.Grid (mem_move_box)
open Stress.Fixed.Construction.Mesh.Root.Block (tile index index_mem mem_tile center)
open Frontier.Letter.Physical (daughter Descends mem_below)
open Layer (Below)
variable {x y z : Site} {r : ℝ} {o : Space}
    {d : ℕ} {t : ↥L.nodes}

open Layer (Sensor Spot Pixel)
variable {σ : Sensor L} {v : ℕ} {p : Issue L n}

open Critical (mem_box_norm)
open Recovery.Layer.Band.Tree (combine index_iff child child_mem offset)
variable {C h : ℕ}

open Layer.Sensor (pins)
variable {mask : Issue L n → Prop} {u : Query L n ℓ N v R o}
    {g : Scene L ℓ N v R o σ}

namespace Scene

variable (g)

include g

theorem near_slot (hi : allowed L ℓ N v R o i)
    (hy : y ∈ StatisticalMechanics.move (L.slot i) (box R)) :
    dist o (centerAt m ℓ N (L.level i) y) ≤ reach v R := by
  apply g.within hi
  rw [point,centerAt,axis_dist (size_pos ..),dist_comm,mul_comm (R+2:ℝ)]
  exact mul_le_mul_of_nonneg_left ((mem_move_box.mp hy).trans
    (le_add_of_nonneg_right (by norm_num))) (size_pos ..).le

theorem all_slots (hi : allowed L ℓ N v R o i) (hd : d ≤ R) :
    StatisticalMechanics.move (L.slot i) (box d) ⊆ box (depthBox m N (cube o v R) (L.level i)) := by
  intro y hy
  have h := mem_move_box.mpr ((mem_move_box.mp hy).trans (Nat.cast_le.mpr hd))
  exact cube_mem hi.1 ((g.near_slot hi h).trans (le_add_of_nonneg_right zero_le_one))

theorem all_mothers (hi : allowed L ℓ N v R o i) (hd : d ≤ R)
    (hy : y ∈ StatisticalMechanics.move (L.slot i) (box d)) :
    ∃ j ∈ group L i d, L.slot j = y := by
  have h := mem_move_box.mpr ((mem_move_box.mp hy).trans (Nat.cast_le.mpr hd))
  obtain ⟨j,hj,hs⟩ := g.slot hi.1 (g.near_slot hi h)
  exact ⟨j,mem_group.mpr ⟨hj,hs.symm ▸ hy⟩,hs⟩

theorem whole (hi : allowed L ℓ N v R o i) (hd : d ≤ R) :
    x ∈ patch L ℓ i d ↔
    index 0 (Layout.radius m ℓ (L.level i)) x ∈ StatisticalMechanics.move (L.slot i) (box d) := by
  constructor
  · intro h
    obtain ⟨j,hj,hx⟩ := mem_patch.mp h
    obtain ⟨he,hs⟩ := mem_group.mp hj
    rw [Layout.pixels,he] at hx
    rwa [mem_tile.mp hx]
  intro hx
  obtain ⟨j,hj,hu⟩ := g.all_mothers hi hd hx
  refine mem_patch.mpr ⟨j,hj,?_⟩
  rw [Layout.pixels,(mem_group.mp hj).1,mem_tile]
  exact hu.symm

theorem outside (hi : allowed L ℓ N v R o i) (hd : d ≤ R) :
    ∀ j ∈ neighborhood (patch L ℓ i d) \ patch L ℓ i d,
      index 0 (Layout.radius m ℓ (L.level i)) j ∉ StatisticalMechanics.move (L.slot i) (box d) :=
  fun _ hj he => (mem_sdiff.mp hj).2 ((g.whole hi hd).mpr he)

theorem root_slot (hi : allowed L ℓ N v R o i) :
    L.slot i ∈ box (depthBox m N (cube o v R) (L.level i)) :=
  cube_slot hi.1 (g.covered hi)

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
