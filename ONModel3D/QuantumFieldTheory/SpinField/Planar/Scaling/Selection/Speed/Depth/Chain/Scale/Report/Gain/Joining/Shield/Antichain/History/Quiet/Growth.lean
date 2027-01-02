module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Quiet.Box
import Mathlib.Tactic.Positivity

/-! Only a bounded prefix can have several retained sites on an empty continuation. Charge its length to the original radius and use the cubic rate thereafter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Course

open Finset Critical
open Stress.Fixed.Construction.Mesh.Root.Block (width index width_pos)
open Recovery.Layer.Band.Tree (combine index_iff)
open StatisticalMechanics.PhaseDiagram.Decay.Product (card_box)
open scoped Classical
variable {m k K R i j : ℕ} {V : Finset Site}
local notation "W" => (Stress.Fixed.Construction.Mesh.Root.Block.width m:ℝ)
set_option maxHeartbeats 750000

def growth (m k R j : ℕ) := ((Stress.Fixed.Construction.Mesh.Root.Block.width m:ℝ)^3)^j * ((Stress.Fixed.Construction.Mesh.Root.Block.width m:ℝ)^(2+k))^R

theorem growth_nonneg (m k R j : ℕ) : 0 ≤ growth m k R j := by
  unfold growth
  positivity

theorem growth_base (hb : 2 ≤ W) (k R j : ℕ) : 1 ≤ growth m k R j :=
  one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (one_le_pow₀ (one_le_two.trans hb)))
    (one_le_pow₀ (one_le_pow₀ (one_le_two.trans hb)))

theorem growth_step (hb : 2 ≤ W) (h : V ⊆ box R) (hk : V.card ≤ k) (j : ℕ) :
    growth m k (R-1) j * W^(2+V.card) ≤ growth m k R (j+1) := by
  have hw := one_le_two.trans hb
  cases R with
  | zero =>
    have hl : 2 + V.card ≤ 3 := Nat.add_le_add_left (singleton_bound h) 2
    simp only [growth,Nat.zero_sub,pow_zero,mul_one]
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw hl) (by positivity)
  | succ n =>
    rw [growth,growth,Nat.succ_sub_one,mul_assoc,pow_succ (W^3) j,pow_succ (W^(2+k)) n]
    refine mul_le_mul (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hw))
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw (Nat.add_le_add_left hk 2)) ?_)
      ?_ ?_ <;> positivity

theorem growth_le (hb : 2 ≤ W) (hi : i ≤ j) (k R : ℕ) :
    growth m k R i ≤ growth m k R j :=
  mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (one_le_pow₀ (one_le_two.trans hb)) hi) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Course
end
