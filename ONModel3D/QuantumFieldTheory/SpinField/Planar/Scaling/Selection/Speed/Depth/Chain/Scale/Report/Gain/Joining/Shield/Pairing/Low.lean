module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Pairing.High
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Charge the bounded representative only on maximal branches.
Each branch uses its endpoint and its own marks once. The price
recovers any loss on marks at a fixed increase of exponential rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Pairing

open Precision.Forest
open MeasureTheory Network Network.Flow Network.Diagram
open Acceleration.Support (Fiber)
open UniqueCFT.Report (Law)
open Real (exp)

variable {κ : Type} {F : Frame κ} {u v r s L K : ℝ} {n : ℕ}
    {P : Fin n → Finset Site} {Y : Finset Site} {η : Wide}
    {Ω : Type}
    (A : Acceleration.Support.Layout F u v r s P Y)
    (w : ∀ i, Fiber F u r (P i))
    (X : ∀ i, Branch (form (kinds (A.family w i))) → Ω → ℝ)

open Network.Diagram.Forest

variable {c : ℝ}

theorem branch_sum (f : Flow.Family) (S : Finset (Branch (form (kinds f)))) :
    ∑ i ∈ S, (1 + (length i : ℝ)) ≤ complexity f := by
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (f := fun i => 1 + (length i : ℝ)) (by intros; positivity)).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,card_univ,card_branch,
    endpoints_form,← Nat.cast_sum,sum_length,marks_form]
  change (f.1:ℝ) + Flow.count f.2 ≤ complexity f
  exact add_le_add (le_add_of_nonneg_left zero_le_one) le_rfl

def Limited (a b c : ℝ) (f : Flow.Family) (U : Branch (form (kinds f)) → Ω → ℝ) :=
  ∀ i ∈ children a b (picture f) univ none, ∀ ω, |U i ω| ≤ exp (c * (1 + length i))

theorem bounded {a b : ℝ} {f : Flow.Family} {U : Branch (form (kinds f)) → Ω → ℝ}
    (hc : 0 ≤ c) (ht : Limited a b c f U) (ω : Ω) :
    |Precision.Forest.reading a b (picture f) U none ω| ≤ exp (c * complexity f) := by
  simp only [Precision.Forest.reading,Finset.prod_apply,Finset.abs_prod]
  refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i hi => ht i hi ω)).trans ?_
  rw [← Real.exp_sum,← Finset.mul_sum]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (branch_sum _ _) hc)

theorem recover {a b d C D ρ ε e : ℝ} (h : Precision.Forest.Control a b d C D ρ ε)
    (he : 0 ≤ e) (R : ℝ) (f : Flow.Family) :
    exp (c * complexity f) ≤
      scaleWeight C ρ e ε R f * exp ((c - Real.log ρ) * complexity f) := by
  have hm := Real.log_nonpos h.decay.le h.upper
  have hg : 0 ≤ gaps f.2 R := Volume.nonneg _ _ _
  have hw : ρ ^ Flow.count f.2 ≤ scaleWeight C ρ e ε R f := by
    have hp := h.slack
    unfold scaleWeight
    refine le_trans (le_mul_of_one_le_left (pow_nonneg h.decay.le _)
      (one_le_pow₀ (n := f.1) h.one)) ?_
    exact le_mul_of_one_le_right (mul_nonneg (pow_nonneg (zero_le_one.trans h.one) _)
      (pow_nonneg h.decay.le _)) (Real.one_le_exp_iff.mpr (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le)
  rw [← Real.exp_log (pow_pos h.decay (Flow.count f.2)),Real.log_pow,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have ht : (Flow.count f.2:ℝ) ≤ complexity f := le_add_of_nonneg_left (by positivity)
  linarith only [mul_le_mul_of_nonpos_right ht hm]

theorem low
    (h : Precision.Forest.Control F.protect F.ratio.val L F.cost K (markPrice F.ratio.val)
      (η.val*gapRate F.ratio.val)) (hc : 0 ≤ c)
    (ht : ∀ i, Limited F.protect F.ratio.val c (A.family w i) (X i)) (ω : Ω) :
    |(∏ i, Precision.Forest.reading F.protect F.ratio.val (picture (A.family w i)) (X i) none) ω| ≤
      totalPrice F u r P η w * exp ((c - Real.log (markPrice F.ratio.val)) * total A w) := by
  simp only [Finset.prod_apply,Finset.abs_prod]
  rw [totalPrice,total,Finset.mul_sum,Real.exp_sum,← Finset.prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => (bounded hc (ht i) ω).trans ?_
  rw [← price_place F η.val (A.center i) (A.scale i) (w i).val]
  exact recover h η.nonneg ((A.scale i).val*2) (A.family w i)

end Pairing

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
