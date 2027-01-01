module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Gate
import Mathlib.Tactic.Positivity

/-! Charge each position once across the entire set of possible
activations. The multiplicity depends only on the alphabet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber)
open Acceleration.Start (cost_nonneg)

variable {κ I Z : Type} [Fintype I] [Fintype Z] [DecidableEq I]
    {F : Frame κ} {η θ : Wide} {u r B C : ℝ} {X : Finset Site}

open Acceleration.Start.Local
open Network.Volume

variable {b : ℝ}

namespace Gate

variable (G : Gate I F u r X)

omit [Fintype I] in
theorem sum_bound (P : I → Image F u r X b C) (S M : Finset I)
    (w : Fiber F u r X) (hb : 0 < b) (hu : b ≤ 2) (hC : 0 ≤ C) (hr : 0 < r) :
    ∑ i ∈ M, ‖(G.cell (P i) S (some i)).run w‖ ≤
      (X.card + Slot.size F w.val) * (bill F b r * C) := by
  let R := fun i => G.cell (P i) S (some i)
  have hh := inverse_integrable hb hu w.val (region_finite hr X)
  have he (i) : ‖(R i).run w‖ ≤ ∫ z in region r X, |(R i).weight w z| :=
    N.weighted_bound _ _ _
  refine (sum_le_sum (fun i _ => he i)).trans ?_
  rw [← integral_finsetSum _ fun i _ => ((R i).integrable_weight w).abs]
  refine (integral_mono (integrable_finsetSum _ fun i _ => ((R i).integrable_weight w).abs)
    (hh.mul_const C) (fun z => G.point P S M w z hb hC)).trans ?_
  rw [integral_mul_const,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (bulk_cost F hb hu (mul_nonneg (by positivity) unitVolume_pos.le)
      w.val (region_finite hr X) (region_volume hr X)) hC

variable (P : ∀ (_ : Wide) (j : ℕ) (_ : Finset I) (_ : I) (_ : Z), Image F u r X b (C^(j+1)))

def fee (F : Frame κ) (b r C : ℝ) (Z : Type) [Fintype Z] :=
  max 1 (Fintype.card Z * bill F b r) * C

def patch (G : Gate I F u r X)
    (P : ∀ (_ : Wide) (j : ℕ) (_ : Finset I) (_ : I) (_ : Z), Image F u r X b (C^(j+1)))
    (hb : 0 < b) (hu : b ≤ 2) (hC : 0 ≤ C) (hr : 0 < r) :
    Patch I Z F u r X η θ (fee F b r C Z) where
  run a j S i z w := N.reindex Prod.snd measurable_snd
    ((G.cell (P a j S i z) S (some i)).run w)
  positive := mul_nonneg (zero_le_one.trans (le_max_left ..)) hC
  measured a j S i z f := by
    simp only [N.eval_reindex]
    exact (G.cell (P a j S i z) S (some i)).test _
  bound a _ _ j S w := by
    rw [sum_comm]
    refine le_trans (b := ∑ _z : Z, (X.card + Slot.size F w.val) *
      (bill F b r * C^(j+1))) (sum_le_sum fun z _ => ?_) ?_
    · exact le_trans (sum_le_sum fun i _ => N.reindex_bound _ _ _)
        (G.sum_bound (fun i => P a j S i z) S Sᶜ w hb hu (pow_nonneg hC _) hr)
    rw [sum_const,card_univ,nsmul_eq_mul,mul_left_comm,← mul_assoc _ (bill F b r),fee,mul_pow]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hC _))
      (add_nonneg (Nat.cast_nonneg _) (cost_nonneg ..))
    exact (le_max_right _ _).trans (le_self_pow₀ (le_max_left ..) (Nat.succ_ne_zero _))

end Gate

end Activation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
