module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Coarse.Insert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Cost.Depth.Bound
import Mathlib.Tactic.Ring

/-! A packet pays four powers per occupied cell and the reserved powers of the depth. A quiet transition on a large linked set pays the full loss of scale by contraction alone. -/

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

theorem packet_or_empty (p : Marked) : p.1.Nonempty ∨ p = Turn.Draw.empty := by
  by_cases e : p.1 = ∅
  · right
    obtain ⟨D,v⟩ := p
    change D = ∅ at e
    subst D
    exact congrArg (Sigma.mk (∅ : Finset (Finset Site)))
      (funext fun i => (notMem_empty _ i.property).elim)
  exact Or.inl (ne_empty_iff_nonempty.mp e)

theorem packet_cost (hk : 4*log W ≤ k) (hp : Packet H p.1)
    (hd : d = 0 ∨ d = 32*j ∧ p.1.Nonempty) :
    W^(d + 4*s₀) ≤ exp ((k+Toll.toll m (32*j) p) * (s₀:ℝ)) := by
  have h₀ : W^d ≤ exp (Toll.toll m (32*j) p * (s₀:ℝ)) := by
    rcases hd with rfl|⟨rfl,hp'⟩
    · rw [pow_zero]
      exact Real.one_le_exp (mul_nonneg (Toll.toll_nonneg ..) (Nat.cast_nonneg _))
    exact Toll.reserve hp hp'
  have h₁ : W^(4*s₀) ≤ exp (k*(s₀:ℝ)) := by
    refine le_trans ?_ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _)))
    rw [Real.exp_mul_natCast,mul_comm (4:ℝ),show (4:ℝ) = ↑(4:ℕ) by norm_num,
      Real.exp_mul_natCast,Real.exp_log (width_real _),pow_mul]
  rw [pow_add,add_mul,Real.exp_add,mul_comm (exp _)]
  exact mul_le_mul h₀ h₁ (pow_nonneg (Nat.cast_nonneg _) _) (Real.exp_pos _).le

theorem exponent (g : Geometry m H r u δ) (h : Linked H {0} U)
    (hs : S ⊆ U) (hp : Packet H p.1) (hi : 26 ≤ i ∨ 52 ≤ U.card) :
    3*(enlarged m U p).card + (2+(S.card+s₀)) ≤ i+3*U.card+4*s₀ := by
  have h₀ := enlarge_card g h hp
  have h₁ := card_le_card hs
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Coarse
end
