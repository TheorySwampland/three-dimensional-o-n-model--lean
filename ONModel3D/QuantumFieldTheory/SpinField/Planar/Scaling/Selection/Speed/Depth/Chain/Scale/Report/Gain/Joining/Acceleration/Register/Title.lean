module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register.Reach
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Every title is a set of actual parents. A small support has just
one title, and all children near a retained letter have that same
parent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register

open Finset
open Precision.Count (Connected)
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos)
open scoped Classical

variable {X Y Z : Finset Site} {x y z : Site} {H r u δ : ℝ} {m k n : ℕ}
    {D E : Finset (Finset Site)}

theorem anchor_mem (hX : X.Nonempty) : anchor X ∈ X := by
  rw [anchor,dite_eq_left hX]
  exact (X.exists_min_image toLex hX).choose_spec.1

theorem anchor_min (hx : x ∈ X) : toLex (anchor X) ≤ toLex x := by
  have hX : X.Nonempty := ⟨_,hx⟩
  rw [anchor,dite_eq_left hX]
  exact (X.exists_min_image toLex hX).choose_spec.2 _ hx

theorem anchor_singleton (x : Site) : anchor {x} = x :=
  mem_singleton.mp (anchor_mem (singleton_nonempty _))

theorem title_singleton (m : ℕ) (x : Site) :
    title m {x} = {Block.index 0 m x} := by simp [title,anchor_singleton]

theorem title_nonempty (m : ℕ) (hX : X.Nonempty) : (title m X).Nonempty := by
  unfold title
  split
  · exact singleton_nonempty _
  exact hX.image _

theorem child (hX : X.Nonempty) (hy : y ∈ title m X) :
    ∃ x ∈ X, x ∈ Block.tile 0 m y := by
  rw [title] at hy
  split at hy
  · exact ⟨anchor X,anchor_mem hX,Block.mem_tile.mpr (mem_singleton.mp hy).symm⟩
  obtain ⟨x,hx,he⟩ := mem_image.mp hy
  exact ⟨x,hx,Block.mem_tile.mpr he⟩

theorem short (h : Connected H X) (hH : 0 ≤ H)
    (hs : X.card ≤ 54) (hx : x ∈ X) :
    ‖x-anchor X‖ ≤ 54*H := by
  have hh : (X.card:ℝ) ≤ 54 := by exact_mod_cast hs
  exact (h.diam hH hx (anchor_mem h.1)).trans (mul_le_mul_of_nonneg_right hh hH)

theorem covered (h : Connected H X) (hH : 0 ≤ H) (m : ℕ) (hx : x ∈ X) :
    ∃ y ∈ title m X, dist x (Block.center 0 m y) ≤ (m:ℝ)+54*H := by
  rw [title]
  split
  · rename_i hs
    refine ⟨_,mem_singleton_self _,(dist_triangle _ (anchor X) _).trans ?_⟩
    rw [dist_eq_norm x (anchor X),add_comm (m:ℝ)]
    exact add_le_add (short h hH hs hx) (Block.tile_dist (Block.index_mem _ _ _))
  exact ⟨_,mem_image_of_mem _ hx,(Block.tile_dist (Block.index_mem _ _ _)).trans
    (le_add_of_nonneg_right (by positivity))⟩

theorem reads (h : Connected H X) (hH : 0 ≤ H) (hx : x ∈ X)
    (hm : dist x (Block.center 0 m y) + 54*H ≤ m) : y ∈ title m X := by
  have he (a : Site) (ha : dist a x ≤ 54*H) : Block.index 0 m a = y := by
    rw [← Block.mem_tile,Block.tile,Block.mem_move_box,← dist_eq_norm]
    exact (dist_triangle _ x _).trans (by linarith only [hm,ha])
  rw [title]
  split
  · rename_i hs
    have hh := short h hH hs hx
    rw [mem_singleton,eq_comm]
    exact he _ (by rw [dist_comm,dist_eq_norm]; exact hh)
  exact mem_image.mpr ⟨x,hx,he _ (by rw [dist_self]; positivity)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register
end
