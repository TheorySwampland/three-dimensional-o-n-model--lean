module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Coarse.Exponent
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Store three powers of width per covering cell. A nonempty packet restores a uniform size after any preceding quiet interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Coarse

open Finset
open Critical (mem_box_norm)
open StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.Decay.Product (card_box)
open Stress.Fixed.Construction.Mesh.Root.Block
  (width index tile center tile_near index_mem tile_dist mem_move_box tile_disjoint mem_tile)
open Acceleration.Register (Geometry Packet size)
open Turn.Draw (Marked output)
open Join (Linked)
open scoped Classical

variable {H r u δ : ℝ} {m R : ℕ}
    {S T V U X Y : Finset Site} {x y : Site}
local notation "W" => (width m : ℝ)
set_option maxHeartbeats 850000
open Real (exp log)
open Acceleration.Register (width_real)
variable {j i d : ℕ} {k x₀ x₁ t : ℝ} {p : Marked}
local notation "s₀" => size (Sigma.fst p)

def weighted (m : ℕ) (U : Finset Site) (x : ℝ) := (width m:ℝ)^(3*U.card) * x

theorem below_weight (hw : 1 ≤ W) (hx : 0 ≤ x₀) : x₀ ≤ weighted m U x₀ :=
  le_mul_of_one_le_left hx (one_le_pow₀ hw)

theorem charged (g : Geometry m H r u δ) (h : Linked H {0} U)
    (hs : S ⊆ U) (hp : Packet H p.1) (hi : 26 ≤ i ∨ 52 ≤ U.card)
    (hk : 4*log W ≤ k) (hd : d = 0 ∨ d = 32*j ∧ p.1.Nonempty)
    (hx : 0 ≤ x₀) (ht : 0 ≤ t)
    (he : x₁ ≤ W^(2+(S.card+s₀)) * x₀ * t *
      exp (-(k+Toll.toll m (32*j) p) * (s₀:ℝ))) :
    W^d * weighted m (enlarged m U p) x₁ ≤ W^i * weighted m U x₀ * t := by
  have hw : 1 ≤ W := by linarith only [g.broad]
  let a := (k+Toll.toll m (32*j) p) * (s₀:ℝ)
  have h₀ : W^d * (W^(3*(enlarged m U p).card) * W^(2+(S.card+s₀))) ≤
      W^i * W^(3*U.card) * exp a := by
    rw [← pow_add,← pow_add,← pow_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (packet_cost hk hp hd)
      (pow_nonneg (Nat.cast_nonneg _) _))
    rw [← pow_add]
    have h₁ := exponent g h hs hp hi
    exact pow_le_pow_right₀ hw (by omega)
  rw [neg_mul] at he
  unfold weighted
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he (pow_nonneg (Nat.cast_nonneg _) _))
    (pow_nonneg (Nat.cast_nonneg _) _)).trans ?_
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right h₀
    (mul_nonneg (mul_nonneg hx ht) (Real.exp_pos (-a)).le)).trans_eq ?_)
  · unfold a
    exact le_of_eq (by ring)
  calc
    _ = W^i * (W^(3*U.card) * x₀) * t * (exp a * exp (-a)) := by ring
    _ = _ := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Coarse
end
