module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Union.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas.Factor
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! The three-radius contact rule leaves room to assemble both
registered graphs, with exactly the union of their occupied labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Union

open Network Network.Flow Filter MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Spherical.Projection.Registration (Model)
open Atlas (Cell)
open Mixed (Graph)
open Pressure.Convolution (inventory lift project Symmetric reprice)
open Pressure.Convolution.Raw.Surface (erase)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open Acceleration.Start
open Acceleration.Start.Global (atom)
open Acceleration.Start.Global.Seed (Located)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {M : Model F} {n : ℕ}
    {a b θ : Wide} {r B α : ℝ}

set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 1024

local notation "Y" => Cell n
local notation "W" => Surface.State (Cell n) Unit M n
local notation "σ" => (1/(n:ℝ))

open Relabel
open Pressure.Convolution (Pulls)
open Global.Seed (Program Placed)

open Spherical.Projection
open Spherical.Projection.Registration (pool_count pool_length pool_extent)
open Real (exp)

variable {c : Wide}

variable (M) (n)
structure Region where
  left : Finset (Cell n)
  right : Finset (Cell n)
  apart : (Geometry.contact n (3*M.radius) (mul_nonneg (by norm_num) M.radius_pos.le)).Apart
    left right

variable {M n}

def Inside (S : Finset Y) (x : W) := Located x ∧ x.1.seen ⊆ S

theorem inside_measurable (S : Finset Y) : MeasurableSet {x : W | Inside S x} :=
  Global.Seed.measurable_located.inter (Global.contained_measurable S)

def graph (x y : W) := Registration.Patch.union x.2.val y.2.val

def joined (x y : W) : W := pack M (x.1.seen ∪ y.1.seen) (graph x y)

namespace Region

variable (q : Region M n) {x y : Surface.State (Cell n) Unit M n}

theorem away {i j : Y} (hi : i ∈ q.left) (hj : j ∈ q.right) :
    2*(M.radius*σ) < dist i.center j.center := by
  have he : 3*M.radius/n < dist i.center j.center := lt_of_not_ge (q.apart i hi j hj)
  rw [div_eq_mul_one_div,mul_assoc] at he
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 3)
    (mul_nonneg M.radius_pos.le (by positivity))) he

theorem valid_pair (hx : Inside q.left x) (hy : Inside q.right y) :
    M.Valid Cell.center σ (x.1.seen ∪ y.1.seen) (graph x y) := by
  let s : Bool → Finset Y := fun i => if i then y.1.seen else x.1.seen
  have hv : ∀ j, M.Valid Cell.center σ (s j) (Registration.Patch.pair x.2.val y.2.val j) := by
    intro j
    cases j
    · exact hx.1
    exact hy.1
  refine Model.combine hv ?_ ?_
  · intro i j hij a ha b hb
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact q.away (hx.2 ha) (hy.2 hb)
    · rw [dist_comm]
      exact q.away (hx.2 hb) (hy.2 ha)
    exact (hij rfl).elim
  intro j
  cases j
  · exact subset_union_left
  exact subset_union_right

theorem joined_val (hx : Inside q.left x) (hy : Inside q.right y) :
    (joined x y).2.val = graph x y :=
  pack_val (q.valid_pair hx hy)

theorem joined_located (hx : Inside q.left x) (hy : Inside q.right y) :
    Located (joined x y) :=
  pack_located (q.valid_pair hx hy)

theorem joined_inventory (hx : Inside q.left x) (hy : Inside q.right y) :
    inventory (joined x y).2.val = inventory x.2.val + inventory y.2.val := by
  rw [q.joined_val hx hy,graph,Convolution.inventory_union]

end Region

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Union
end
