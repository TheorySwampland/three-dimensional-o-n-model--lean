module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Mark
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! All fine sites of one small object lie near each possible parent.
The same interior test therefore works for every assignment. -/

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


variable (a : Mark D) (hd : X ∈ D)

include hd in
theorem short (h : Connected H X) (hH : 0 ≤ H)
    (hs : X.card ≤ 54) (hx : x ∈ X) :
    ‖x-pick a X‖ ≤ 54*H := by
  have hh : (X.card:ℝ) ≤ 54 := by exact_mod_cast hs
  exact (h.diam hH hx (pick_mem a hd)).trans (mul_le_mul_of_nonneg_right hh hH)

include hd in
theorem covered (h : Connected H X) (hH : 0 ≤ H) (m : ℕ) (hx : x ∈ X) :
    ∃ y ∈ title m a X, dist x (Block.center 0 m y) ≤ (m:ℝ)+54*H := by
  rw [title]
  split
  · rename_i hs
    refine ⟨_,mem_singleton_self _,(dist_triangle _ (pick a X) _).trans ?_⟩
    rw [dist_eq_norm x (pick a X),add_comm (m:ℝ)]
    exact add_le_add (short a hd h hH hs hx) (Block.tile_dist (Block.index_mem _ _ _))
  exact ⟨_,mem_image_of_mem _ hx,(Block.tile_dist (Block.index_mem _ _ _)).trans
    (le_add_of_nonneg_right (by positivity))⟩

include hd in
theorem reads (h : Connected H X) (hH : 0 ≤ H) (hx : x ∈ X)
    (hm : dist x (Block.center 0 m y) + 54*H ≤ m) : y ∈ title m a X := by
  have he (a : Site) (ha : dist a x ≤ 54*H) : Block.index 0 m a = y := by
    rw [← Block.mem_tile,Block.tile,Block.mem_move_box,← dist_eq_norm]
    exact (dist_triangle _ x _).trans (by linarith only [hm,ha])
  rw [title]
  split
  · rename_i hs
    have hh := short a hd h hH hs hx
    rw [mem_singleton,eq_comm]
    exact he _ (by rw [dist_comm,dist_eq_norm]; exact hh)
  exact mem_image.mpr ⟨x,hx,he _ (by rw [dist_self]; positivity)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
