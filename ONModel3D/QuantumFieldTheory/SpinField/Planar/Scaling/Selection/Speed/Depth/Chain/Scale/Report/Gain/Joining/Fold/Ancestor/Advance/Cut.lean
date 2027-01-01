module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Price
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bound the cost of reducing the width of a jet using the tails of its individual coefficients. -/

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
open Update.Dual (Priced)
open Reverse (lift normAt)
open Real (exp)

variable [MeasurableSpace A] [MeasurableSingletonClass A] {q : Letters A}
    {M k r a : ℕ} {B D c ρ : ℝ}

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem lift_coeff (g : Word A M → Direction) (hs : M ≤ s) (j : ℕ) :
    (fun z => coeff j (Posterior.crop hs g z)) = lift hs (fun x => coeff j (g x)) := rfl

theorem cut_cost (hq : ∀ S x, 0 < entries q S x) (hr : 0 < r)
    (hB : 1 ≤ B) (hD : 0 < D) (hc : 0 < c) (hρ : 2*c ≤ ρ)
    {F : ℕ → Reverse.Row A s} (hf : ∀ j < k, Reverse.Cost q r a B (F j))
    (hn : n ≤ M) (hs : M ≤ s) (g : ∀ j, n ≤ j → Word A j → Direction)
    (hg : ∀ j, M ≤ j → j < s → ∀ h : n ≤ j,
      Posterior.Envelope q k r (D*exp (-(ρ*j)))
        (g (j+1) (Nat.le_succ_of_le h) - Posterior.crop (Nat.le_succ j) (g j h))) :
    |coeff k (weighted (Update.average hq s) F (g s (hn.trans hs))) -
      coeff k (weighted (Update.average hq s) F (Posterior.crop hs (g M hn)))| ≤
      ((k:ℝ)+1)*(D*(B*(2^a*Reverse.mass a c*exp (-(c*M))))) := by
  rw [weighted_terms,weighted_terms _ _ (Posterior.crop hs (g M hn)),← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _
    (D*(B*(2^a*Reverse.mass a c*exp (-(c*M))))) ?_).trans_eq ?_
  rotate_left
  · simp only [card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  intro j hj
  rw [real_value,real_value,lift_coeff]
  refine tail_charge (output_cost hq hr hB hf _ (Nat.sub_le k j)) hr
    (zero_le_one.trans hB) hD hc hρ hn hs (fun i h x => coeff j (g i h x)) ?_
  intro i hi hi' h
  have h' := hg i hi hi' h j (mem_range_succ_iff.mp hj)
  simp only [Pi.sub_apply,map_sub] at h'
  exact h'

end Advance


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
