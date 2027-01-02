module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Slot
import Mathlib.Tactic.Ring

/-! Two inverse factors surround the varied matrix. Change the left one first and then the right one, keeping the same middle matrix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Change

open Finset WordJet PowerSeries
open Meet.Graph (Entries inverse_difference)
open Cut.Wall (feeAt fee_ge_one)
open scoped Classical

variable {κ : Type} [Fintype κ] {N : RingSeminorm Direction}
    {X Y B : Matrix κ κ Direction} {δ E K H : ℝ} {L : ℕ}

def loss (κ : Type) [Fintype κ] (L : ℕ) (H K : ℝ) :=
  2 * (Fintype.card κ : ℝ)^2 * 8 * price κ L H K * Cut.Wall.cost L H K

def cap (κ : Type) [Fintype κ] (L : ℕ) (H K : ℝ) :=
  max (limit κ L H K) (loss κ L H K)

theorem cap_one (κ : Type) [Fintype κ] (L : ℕ) (H K : ℝ) :
    1 ≤ cap κ L H K :=
  (limit_one ..).trans (le_max_left ..)

theorem sandwich (hx : Entries N X 8) (hb : Entries N B (E * Cut.Wall.cost L H K)) :
    Entries N (-(X * B * X)) (E * price κ L H K) := by
  intro i j
  rw [Matrix.neg_apply,map_neg_eq_map]
  exact (((hx.mul hb).mul hx) i j).trans_eq (by unfold price; ring)

theorem sandwich_gap (hx : Entries N X 8) (hy : Entries N Y 8)
    (hb : Entries N B (E * Cut.Wall.cost L H K))
    (hg : Entries N (X-Y) (δ * price κ L H K)) :
    Entries N (-(X * B * X) - -(Y * B * Y)) (δ * (E * loss κ L H K)) := by
  have ht := ((hg.mul hb).mul hx).add ((hy.mul hb).mul hg)
  have he : -(X * B * X) - -(Y * B * Y) =
      -((X-Y) * B * X + Y * B * (X-Y)) := by
    rw [sub_mul,sub_mul,mul_sub,sub_add_sub_cancel,neg_sub_neg,neg_sub]
  intro i j
  rw [he,Matrix.neg_apply,map_neg_eq_map]
  exact (ht i j).trans_eq (by unfold loss; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Change
end
