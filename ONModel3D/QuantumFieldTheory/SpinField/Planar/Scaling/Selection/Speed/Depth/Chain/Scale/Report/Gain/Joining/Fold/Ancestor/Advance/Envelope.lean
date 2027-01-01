module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Envelope
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Control an uncentered reading on any subpanel by the real tests at the same support radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

namespace Advance

open Reference
open Recovery.Letter (Word)
open Update.Power (Pair)
open Reverse (Test)
open Marginal

variable {A : Type} [Fintype A] {s d n : ℕ}

open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
open Reverse (lift normAt)
open Real (exp)

variable [MeasurableSpace A] [MeasurableSingletonClass A] {q : Letters A}
    {M k r a : ℕ} {B D c ρ : ℝ}

open Meet.Taylor (table)
open Posterior (crop)

theorem read_envelope (hq : ∀ S x, 0 < entries q S x) (hr : 0 < r)
    (hB : 1 ≤ B) {F : ℕ → Reverse.Row A s}
    (hf : ∀ j < k, Reverse.Cost q r a B (F j))
    (hn : n ≤ s) {g : Word A n → Direction} (hg : Posterior.Envelope q k r D g) :
    |coeff k (weighted (Update.average hq s) F (crop hn g))| ≤
      ((k:ℝ)+1)*(B*(1+n)^a*D) := by
  have hp := zero_le_one.trans hB
  rw [weighted_terms]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (B*(1+n)^a*D) ?_).trans_eq ?_
  · intro j hj
    rw [real_value,lift_coeff]
    exact (output_cost hq hr hB hf _ (Nat.sub_le k j) _ hn _).trans
      (mul_le_mul_of_nonneg_left (hg j (mem_range_succ_iff.mp hj)) (by positivity))
  simp only [card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

theorem weighted_change (hq : ∀ S x, 0 < entries q S x) (hr : 0 < r)
    (hB : 1 ≤ B) {F : ℕ → Reverse.Row A s}
    (hf : ∀ j < k, Reverse.Cost q r a B (F j))
    (hn : n ≤ s) {g u : Word A n → Direction}
    (hg : BoundedJet (table q hq (box n)) k r D (fun x => g x - u x)) :
    |coeff k (weighted (Update.average hq s) F (crop hn g)) -
      coeff k (weighted (Update.average hq s) F (crop hn u))| ≤
      ((k:ℝ)+1)*(B*(1+n)^a*D) := by
  have h := read_envelope hq hr hB hf hn (Posterior.from_jet hq hr hg)
  simpa only [weighted,crop,Function.comp_apply,mul_sub,sum_sub_distrib,map_sub] using h

end Advance


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
