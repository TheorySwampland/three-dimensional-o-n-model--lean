module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Mixed.Crop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Control a translated mixed product without any uniform bound on its separate projected legs. Both uncut moments are taken under the original law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Mixed

open Critical Filter Finset Real TreeJet WordJet PowerSeries Reference
open Lag.Puncture
open Lag.Puncture.Condition (Strong Moderate Rule)
open Lag.Translate (Tracks)
open Fold.Density
open scoped Classical Topology

variable {Ω : Type} [Fintype Ω] {Q : Model Ω} {k j : ℕ} {D : ℝ}
    {F : Ω → Direction}

variable {A X : Type} [Fintype A] [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Expansion ℕ A X} {s : ℕ} {x : X} {S : Finset Site} {a : Site}
    {Y Z : (↥S → A) → Direction} {B : ℝ} {hb : Baseline U s (-(j:ℤ))}

local notation "Q₀" => table hb S x

omit [Fintype A] [Nonempty A] in
theorem tracks (h : Tracks a Y Z) : Tracks a (clipped k j D Y) (clipped k j D Z) :=
  fun z => congrArg (Density.Crop.cut 1 (4*D) k j 0) (h z)

set_option maxHeartbeats 1200000 in
theorem shift (hD : 0 < D) (hB : Condition.Budget Q₀ k (exp (D*j)))
    (hk : (k+1:ℝ) ≤ exp (D*j)) (hl : 3 ≤ exp (D*j))
    (hc : Consistent U s (-(j:ℤ))) (hm : Exchange.Lift.Move U s (-(j:ℤ)) x S k B (exp (-(10*D)*j)))
    (ha : ‖a‖ ≤ B) (h : Tracks a Y Z)
    (hy : Moderate Q₀ k (exp (D*j)) Y) (hz : Moderate Q₀ k (exp (D*j)) Z) :
    testNorm k 1 ((Q₀).law Y - (Q₀).law Z) ≤ (exp (D*j))⁻¹ := by
  have ht := (tracks (k := k) (j := j) (D := D) h).law hb hc hm ha (exp_pos _)
    (clipped_le Y) (exp_pos _).le
  have hv := (clipped_cost hD hB hy).trans
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (show -(31*D) ≤ -(4*D) by linarith only [hD]) (Nat.cast_nonneg _)))
  have hw := (clipped_cost hD hB hz).trans
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (show -(31*D) ≤ -(4*D) by linarith only [hD]) (Nat.cast_nonneg _)))
  rw [← neg_sub,map_neg_eq_map] at hw
  have hu : ((k:ℝ)+1)^2 * exp (4*D*j) * exp (-(10*D)*j) ≤ exp (-(4*D)*j) := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hk 2) (exp_pos _).le) (exp_pos _).le).trans_eq ?_
    rw [sq,← exp_add,← exp_add,← exp_add]
    congr 1
    ring
  refine (WordJet.Refine.triangle ..).trans
    ((add_le_add hv ((WordJet.Refine.triangle ..).trans (add_le_add (ht.trans hu) hw))).trans ?_)
  have hx := mul_le_mul_of_nonneg_right hl (exp_pos (-(4*D)*j)).le
  rw [← exp_add] at hx
  rw [← exp_neg]
  refine le_trans ?_ (le_trans hx (exp_le_exp.mpr ?_))
  · linarith
  linarith only [mul_nonneg hD.le (Nat.cast_nonneg (α:=ℝ) j)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Mixed
end
