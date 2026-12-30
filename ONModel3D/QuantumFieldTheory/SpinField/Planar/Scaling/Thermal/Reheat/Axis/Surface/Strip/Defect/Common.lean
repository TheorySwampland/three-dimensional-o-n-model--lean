module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Four
import Mathlib.Tactic.Ring

/-! One real reading supplies the moments of both thermal exterior matrices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Mark

open Matrix
open Planar.Recovery.Plane.Balance.Heat.Board
open Planar.Recovery.Plane.Defect.Mark (Index span stack word)
open scoped Classical Kronecker

variable (β : Length.Band)

open Equator.Loop.Time.Light
open Planar.Recovery.Plane.Defect
open Planar.Recovery.Plane.Defect.Mark
  (Axis Ends Record fee signs JointIndex distribute joint_fee flags flag_eq outsideEnds
   singleEnds)
open Planar.Recovery.Plane.Balance.Heat.Board.Pillow (Active surface outerLabels)
open Planar.Recovery.Plane.Balance.Heat.Board.Pillow.Tile (Outer)
open Planar.Recovery.Plane.Balance.Optimize (twice copies)
open Planar.Recovery.Plane.Pressure.Thermal.Pillow (alternate four)
open Strip.Board.Pillow.Tile (exterior)

set_option synthInstance.maxSize 2048

section

variable (d : ℕ+) (L k n : ℕ) (A : ℕ+)
local notation "I" => Active d L n
local notation "S" => A * span L k

def payment {u : ℕ+} (h : Matrix I I ℝ) (e : Ends n S d u) : ℝ :=
  ∑ z : Record I A, fee h z * fill β (signs d L k n A z) e

end

section

variable (d a u c : ℕ+) (L k n : ℕ) (A : ℕ+)

local notation "I" => Active d L n
local notation "TS" => A * span L k

private theorem separate_fee (h : Matrix I I ℝ) (v : Outer n (TS).val d a u c) :
    (∑ z : JointIndex A I, (∏ j, copies h (z j).1 (z j).2) *
      exterior β (flags d L k n A a u c z) v) =
    supplied β (payment β d L k n A h) v := by
  let f (r t : Bool) (z : Record I A) :=
    fee h z * fill β (signs d L k n A z) (outsideEnds (S := TS) v r t)
  calc
    _ = ∑ z : Bool → Bool → Record I A, base β (S := TS) v * (∏ r, ∏ t, f r t (z r t)) := by
      refine Fintype.sum_equiv (distribute A I) _ _ fun z => ?_
      rw [joint_fee A I]
      erw [← fill_four β (S := TS) (flags d L k n A a u c z) v]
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
      ∏ i, Strip.Board.Pillow.weight β W H fourᶜ (stack A (span L k) (fun j => word L k e₄ (z j))) v i) =
      ∑ v : Outer n (TS).val d a u c, exterior β (flags d L k n A a u c z) v := by
  exact Fintype.sum_equiv (Pillow.Tile.arrangeOuter d a u c n (TS).val) _ _
    (fun v => Strip.Board.Pillow.Tile.product_outer β d a u c _ v)

set_option maxHeartbeats 1200000 in
theorem four_power (h : Matrix I I ℝ) :
    ((gram β D₄ L k n e₄ (twice (twice (twice h))))^A.val).trace =
      ∑ v : Outer n (TS).val d a u c, supplied β (payment β d L k n A h) v := by
  rw [surface_power]
  change (∑ z : JointIndex A I, (∏ j, copies h (z j).1 (z j).2) *
    ∑ v : Pillow.Pieces W H fourᶜ n (TS).val,
      ∏ i, Strip.Board.Pillow.weight β W H fourᶜ (stack A (span L k) (fun j => word L k e₄ (z j))) v i) = _
  simp_rw [price_sum β d a u c L k n A]
  conv_lhs =>
    arg 2
    ext z
    erw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => separate_fee β d a u c L k n A h v

end

section Single

variable (d a u c : ℕ+) (L k n : ℕ)

local notation "W" => Cell.split d a
local notation "H" => Cell.split u c
local notation "I" => Active d L n
local notation "E₁" => Cell.tiles true

def large (h : Matrix I I ℝ) :=
  gram β (Cell.board d a u c true) L k n (Cell.faces d a u c true L n) (twice h)

def small (h : Matrix I I ℝ) :=
  gram β (surface (alternate d a) (alternate u c) fourᶜ) L k n
    (outerLabels d a u c L n) (twice (twice (twice h)))

variable (A : ℕ+)
local notation "TS" => A * span L k

private theorem single_price (z : Record I A) :
    let e := Cell.faces d a u c true L n
    (∑ v : Pillow.Pieces W H E₁ n (TS).val,
      ∏ i, Strip.Board.Pillow.weight β W H E₁ (stack A (span L k) (fun j => word L k e (z j))) v i) =
    ∑ v : Pillow.Pieces W H E₁ n (TS).val, singleBase β d a u c (S := TS) v *
      fill β (signs d L k n A z) (singleEnds d a u c v) :=
  Finset.sum_congr rfl fun v _ => single_weight β d a u c L k n A z v

set_option maxHeartbeats 1000000 in
theorem single_power (h : Matrix I I ℝ) :
    ((large β d a u c L k n h)^A.val).trace =
      ∑ v : Pillow.Pieces W H E₁ n (TS).val,
        singleBase β d a u c (S := TS) v * payment β d L k n A h (singleEnds d a u c v) := by
  let e := Cell.faces d a u c true L n
  refine (surface_power β W H E₁ L k n e (twice h) A).trans ?_
  change (∑ z : Record I A, fee h z *
    ∑ v : Pillow.Pieces W H E₁ n (TS).val,
      ∏ i, Strip.Board.Pillow.weight β W H E₁ (stack A (span L k) (fun j => word L k e (z j))) v i) = _
  conv_lhs =>
    arg 2
    ext z
    erw [single_price β d a u c L k n A z,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold payment
  erw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => mul_left_comm _ _ _

end Single

section Compare

variable {d a u c S : ℕ+} {n k : ℕ} (D : Axis k d a) (U : Axis k u c)

theorem small_total (h : Ends n S d u → ℝ) :
    (Defect.Chess.double β n S).total (Slab.Chess.square (localMark β D U h)) =
      Complex.ofReal (∑ y : Pillow.Tile.Outer n S.val d a u c, supplied β h y) := by
  rw [← grid_total]
  exact whole_total β n S (alternate d a) (alternate u c) D.square_length U.square_length
    ((k+1+D.pad.val : ℕ) : ZMod (2*(k+1))) ((k+1+U.pad.val : ℕ) : ZMod (2*(k+1)))
      _ _ (small_mark β D U h)

include D U in
set_option maxHeartbeats 1200000 in
theorem marks (j L l n : ℕ) {A C : ℕ+}
    (hx : d.val + A.val = 2*2^j*(k+1)) (hy : u.val + C.val = 2*2^j*(k+1))
    (h : Matrix (Active d L n) (Active d L n) ℝ) :
    Defect.Chess.Marks β n j k (span L l)
      (large β d A u C L l n h) (small β d a u c L l n h) := by
  intro p
  let f : Ends n (p * span L l) d u → ℝ := payment β d L l n p h
  refine ⟨localMark β D U f,?_,?_⟩
  · exact (large_total β D U hx hy f).trans
      (congrArg Complex.ofReal (single_power β d A u C L l n p h).symm)
  · exact (small_total β D U f).trans
      (congrArg Complex.ofReal (four_power β d a u c L l n p h).symm)

end Compare

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Mark
end
