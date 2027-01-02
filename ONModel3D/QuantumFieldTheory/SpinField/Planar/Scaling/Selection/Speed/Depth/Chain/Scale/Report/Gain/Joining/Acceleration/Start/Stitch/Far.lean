module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch.Pooled
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch.Quiet
import Mathlib.Tactic.Linarith

/-! Each original marked disk lies in the sphere ball of twice its final scale. This test uses the actual pole of each item. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch

open Finset Network Network.Flow Network.Flow.Mark
open Letter.Period.Magnetic.Insertion.Tree (Branch Wall Template)
open Spherical Spherical.Mixed
open Spherical.Mixed.Magnetic (Carries Compatible allowed)
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

variable {κ J ι : Type} [CommRing J] {z w u : Atlas.Space}
    {x : Branch (Space J) ι} {a : J} {h t : Space J}
    {L H P : Space J →ₗ[J] J}

open Speed.Depth.Radial.Magnetic.Word
open Network.Flow.Room (markSet)
open Letter.Period.Magnetic.Insertion.Tree.Route (packet hit physical sample mark_injective)
variable [Fintype κ] [Algebra ℝ J] (b : Book κ) (D : Module.End J (κ → J))
    (C : Matrix κ κ J) (L H : Space J →ₗ[J] J) (F : Frame κ)

    (w Y : Atlas.Space) (g : Graph) (f : ℕ → ι)
    (hf : Fit F) (hg : Legal F.protect F.ratio.val (g.place w).2)

local notation "σ" => form (kinds (g.place w))
local notation "p₀" => Tree.data (g.place w)
local notation "r₀" => Graph.initial g w

open Spherical.Projection.Registration (Model position)
open Spherical.Projection.Registration.Patch (pair Separated)
open Spherical.Projection.Registration.Patch.Cut (left right Packed OpenAt)
variable {w g} {G : Graph} {M : Model F}
local notation "U₀" => Spherical.Projection.Registration.Patch.union g G

open Letter.Period.Magnetic.Insertion.Tree (Reading)
open Network.Flow.Room (mem_markSet pair_mark mark_index)
local notation "f₁" => send id (left g G)
local notation "f₂" => send id (right g G)
local notation "p₁" => Spherical.Projection.Registration.Patch.pair g G
local notation "X₀" => output b D C L H F (U₀) w Y
local notation "X₁" => output b D C L H F g w Y
local notation "X₂" => output b D C L H F G w Y
set_option maxHeartbeats 1000000

local notation "ρ" => QFTInfra.Foundation.radius

omit [Fintype κ] in
theorem safe_radius (x : Item) {j : ℕ} (hj : j ≤ x.marks-1) :
    (Book.sphere F.ratio x.seat j).2.val ≤ x.last F.ratio.val := by
  have hs : x.seat.2.val = x.first := by cases x <;> rfl
  rw [Item.last_eq]
  change x.seat.2.val * F.ratio.val^j ≤ _
  rw [hs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ F.ratio_ge hj) x.first_pos.le

omit [Fintype κ] in
theorem disk_hit (hY : ‖Y‖ = 1) (i : Fin g.word.1) (j : ℕ)
    (hj : j ≤ (g.word.2 i).marks-1)
    (hi : 2*g.finalScale F.ratio.val i ≤ dist (g.point i) (-g.pole i))
    (hn : Y ≠ -g.pole i)
    (h : hit (Atlas.coord (g.pole i) Y) (Book.sphere F.ratio (g.word.2 i).seat j) = true) :
    dist Y (g.point i) < 2*g.finalScale F.ratio.val i := by
  let y := Atlas.coord (g.pole i) Y
  let x := g.word.2 i
  have hc : x.seat.1 = x.center := by cases x <;> rfl
  have hy : ρ (y-x.center) < x.last F.ratio.val := by
    rw [← hc]
    exact lt_of_lt_of_le (of_decide_eq_true h) (safe_radius F x hj)
  let r := Atlas.unit x.center * ρ (y-x.center)
  have hr : r < g.finalScale F.ratio.val i :=
    mul_lt_mul_of_pos_left hy (Atlas.unit_pos _)
  have he : r ≤ Real.sqrt (Atlas.unit x.center) := by
    rw [Graph.point,Graph.chart_pole (g.unit i)] at hi
    exact hr.le.trans (le_of_mul_le_mul_left hi (by norm_num))
  have hp : 0 ≤ r := mul_nonneg (Atlas.unit_pos x.center).le (Real.sqrt_nonneg _)
  have hm := Graph.nearby (g.unit i) (y := y) hp he le_rfl
  rw [show Atlas.chart (g.pole i) y = Y from Atlas.chart_coord (g.unit i) hY hn] at hm
  exact hm.trans_lt (mul_lt_mul_of_pos_left hr (by norm_num))

omit [Fintype κ] in
include hf in
theorem misses (h : Packed M g) (hY : ‖Y‖ = 1)
    (hfar : ∀ i, (g.word.2 i).marks ≠ 0 →
      2*g.finalScale F.ratio.val i ≤ dist Y (g.point i)) :
    Miss F g Y := by
  intro i j hj
  rw [side]
  split
  · rfl
  next hn =>
    apply Bool.eq_false_of_not_eq_true
    intro ht
    have hl : 2 ≤ M.guard := by
      linarith only [Book.bound hf,Spherical.Projection.Registration.Patch.Cut.guard hf M]
    have hi := (mul_le_mul_of_nonneg_right hl
      (Graph.final_pos (g := g) F.ratio_ge (seat g i)).le).trans (h.internal _)
    exact (hfar (seat g i) (pick_chained (kinds g.word) i)).not_gt
      (disk_hit F Y hY (seat g i) j hj hi hn ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch
end
