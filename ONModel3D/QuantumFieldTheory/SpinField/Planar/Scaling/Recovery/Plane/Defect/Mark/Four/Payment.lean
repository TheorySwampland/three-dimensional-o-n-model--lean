module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Mark.Payment
import Mathlib.Tactic.Ring

/-! Sum the weighted angular labels over all repeated openings.
The same function of four neighbouring rows occurs independently at
each aperture. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark

open Matrix Balance.Heat.Board
open Balance.Heat.Board.Pillow (Active)
open Balance.Heat.Board.Pillow.Tile (Outer exterior)
open Balance.Optimize (D E F G twice copies)
open Pressure.Thermal.Pillow (alternate four)
open scoped Classical Kronecker

set_option synthInstance.maxSize 2048

variable (d a u c : ℕ+) (L k n : ℕ) (A : ℕ+)

local notation "I" => Active d L n
local notation "TS" => A * span L k

private theorem separate_fee (h : Matrix I I ℝ) (v : Outer n (TS).val d a u c) :
    (∑ z : JointIndex A I, (∏ j, copies h (z j).1 (z j).2) *
      exterior (flags d L k n A a u c z) v) =
    supplied (payment d L k n A h) v := by
  let f (r t : Bool) (z : Record I A) :=
    fee h z * fill (signs d L k n A z) (outsideEnds (S := TS) v r t)
  calc
    _ = ∑ z : Bool → Bool → Record I A, base (S := TS) v * (∏ r, ∏ t, f r t (z r t)) := by
      refine Fintype.sum_equiv (distribute A I) _ _ fun z => ?_
      rw [joint_fee A I]
      erw [← fill_four (S := TS) (flags d L k n A a u c z) v]
      simp only [flag_eq,f,Finset.prod_mul_distrib]
      ring
    _ = _ := by
      rw [← Finset.mul_sum,Space.sum_quad f]
      rfl

local notation "W" => alternate d a
local notation "H" => alternate u c
local notation "D₄" => Pillow.surface W H fourᶜ
local notation "e₄" => Pillow.outerLabels d a u c L n

private theorem price_sum (z : JointIndex A I) :
    (∑ v : Pillow.Pieces W H fourᶜ n (TS).val,
      ∏ i, Pillow.weight W H fourᶜ (stack A (span L k) (fun j => word L k e₄ (z j))) v i) =
      ∑ v : Outer n (TS).val d a u c, exterior (flags d L k n A a u c z) v := by
  exact Fintype.sum_equiv (Pillow.Tile.arrangeOuter d a u c n (TS).val) _ _
    (fun v => Pillow.Tile.product_outer d a u c _ v)

set_option maxHeartbeats 1200000 in
theorem four_power (h : Matrix I I ℝ) :
    ((gram D₄ L k n e₄ (twice (twice (twice h))))^A.val).trace =
      ∑ v : Outer n (TS).val d a u c, supplied (payment d L k n A h) v := by
  rw [surface_power]
  change (∑ z : JointIndex A I, (∏ j, copies h (z j).1 (z j).2) *
    ∑ v : Pillow.Pieces W H fourᶜ n (TS).val,
      ∏ i, Pillow.weight W H fourᶜ (stack A (span L k) (fun j => word L k e₄ (z j))) v i) = _
  simp_rw [price_sum d a u c L k n A]
  conv_lhs =>
    arg 2
    ext z
    erw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => separate_fee d a u c L k n A h v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark
