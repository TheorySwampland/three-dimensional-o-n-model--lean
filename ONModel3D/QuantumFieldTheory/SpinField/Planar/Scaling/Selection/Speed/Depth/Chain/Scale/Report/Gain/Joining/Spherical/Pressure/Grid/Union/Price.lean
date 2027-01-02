module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Relabel.Gate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed.Placed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Apart

/-! A nonempty pool costs at most the product of the two charges
even when each factor started at a higher activation width. -/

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

theorem price_mono (M : Model F) (s : ℝ) (g : Graph) (hab : a.val ≤ b.val) :
    Surface.price M s a g ≤ Surface.price M s b g := by
  rw [Surface.price,Surface.price]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab (Surface.size_nonneg ..)))
    (mul_nonneg (pow_pos M.cost_pos _).le (pow_pos M.mark_pos _).le)

theorem joined_price (M : Model F) (a : Wide) (s : ℝ) (g h : Graph) :
    Surface.price M s a (Registration.Patch.union g h) ≤ Surface.price M s a g * Surface.price M s a h := by
  let p := Registration.Patch.pair g h
  refine le_trans (b := ∏ i, Surface.price M s a (p i)) ?_ ?_
  · change Surface.price M s a (Registration.pool p) ≤ _
    unfold Surface.price
    rw [pool_count,pool_length,prod_mul_distrib,prod_mul_distrib,
      prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,← Real.exp_sum,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (pool_extent F p s) a.nonneg))
      (mul_nonneg (pow_pos M.cost_pos _).le (pow_pos M.mark_pos _).le)
  rw [Fintype.prod_bool]
  exact le_of_eq (mul_comm ..)

def share (a b c : Wide) (x y : W) :=
  Surface.price M σ a (Registration.Patch.union x.2.val y.2.val) / (Surface.charge b x * Surface.charge c y)

theorem share_pos (a b c : Wide) (x y : W) : 0 < share a b c x y :=
  div_pos (Surface.price_pos ..) (mul_pos (Surface.charge_pos ..) (Surface.charge_pos ..))

theorem share_le (hab : a.val ≤ b.val) (hac : a.val ≤ c.val) (x y : W) :
    share a b c x y ≤ 1 := by
  refine (div_le_iff₀ (mul_pos (Surface.charge_pos ..) (Surface.charge_pos ..))).mpr ?_
  rw [one_mul]
  exact (joined_price M a _ _ _).trans (mul_le_mul (price_mono M σ _ hab) (price_mono M σ _ hac)
    (Surface.price_pos ..).le (Surface.price_pos ..).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Union
end
