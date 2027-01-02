module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Union.Measurable

/-! The two-slot product is tested separately by bounded measurable
tables. At charged point masses its two input prices cancel exactly. -/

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

namespace Region

variable (q : Region M n) (a b c : Wide)

def product : N W →ₗ[ℝ] N W →ₗ[ℝ] N W :=
  LinearMap.mk₂ ℝ (fun x y => q.assemble a b c (N.product x y))
    (fun x y z => by rw [map_add,_root_.add_apply,map_add])
    (fun t x y => by rw [map_smul,_root_.smul_apply,map_smul])
    (fun x y z => by rw [map_add,map_add])
    (fun t x y => by rw [map_smul,map_smul])

theorem pull_left (y : N W) : Pulls fun x => q.product a b c x y :=
  (q.pull_assemble a b c).comp
    (show Pulls (fun x : N W => N.product x y) from fun T => ⟨N.average y T,fun _ => rfl⟩)

theorem pull_right (x : N W) : Pulls (q.product a b c x) := by
  have hp : Pulls (N.product x : N W →L[ℝ] N (W × W)) := by
    intro T
    refine ⟨N.average x (N.pull Prod.swap (fun _ => 1) measurable_swap measurable_const
      zero_le_one (fun _ => abs_one.le) T),fun y => ?_⟩
    change N.eval _ (N.product x y) T = _
    rw [← N.product_swap y x,N.eval_push,N.eval_product]
  exact (q.pull_assemble a b c).comp hp

theorem product_point (x y : W) :
    q.product a b c (N.dirac x) (N.dirac y) = q.weight a b c (x,y) • N.dirac (joined x y) := by
  change q.assemble a b c (N.product (N.dirac x) (N.dirac y)) = _
  rw [N.product_dirac,assemble,N.push_dirac]

variable {a b c}

theorem product_atom (hab : a.val ≤ b.val) (hac : a.val ≤ c.val) (x y : W) :
    q.product a b c (atom b x) (atom c y) =
      if Inside q.left x ∧ Inside q.right y then atom a (joined x y) else 0 := by
  rw [atom,atom,map_smul (q.product a b c),LinearMap.smul_apply,map_smul,product_point,weight]
  dsimp only
  split
  next h =>
    rw [min_eq_right (share_le hab hac x y),smul_smul,smul_smul,share,
      mul_div_cancel₀ _ (mul_pos (Surface.charge_pos ..) (Surface.charge_pos ..)).ne']
    rw [atom,Surface.charge,q.joined_val h.1 h.2]
    rfl
  rw [zero_smul,smul_zero,smul_zero]

end Region

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Union
end
