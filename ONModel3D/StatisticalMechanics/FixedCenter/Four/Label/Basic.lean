module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Label.Definition
import Mathlib.Tactic

/-! The edge probabilities and the probability of a fixed label set are
measurable functions of the original world and take values in [0,1]. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Label

open MeasureTheory ProbabilityTheory Finset Filter Four.Stream
open Leaf (Side)
open Five.Angular (Flow)
open scoped Topology

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ b C K R A : ℝ}
variable {n : Flow (Side E)} {I : Finset E} {e : E} {ω x y : World N V E m}

theorem keep_nonneg (C K R : ℝ) (n : Flow (Side E)) (ω : World N V E m) (e : E) :
    0 ≤ keep C K R n ω e := by
  unfold keep
  split
  · exact Clip.weight_nonneg _ _ _
  exact le_rfl

theorem keep_le_one (C K R : ℝ) (n : Flow (Side E)) (ω : World N V E m) (e : E) :
    keep C K R n ω e ≤ 1 := by
  unfold keep
  split
  · exact Clip.weight_le_one _ _ _
  exact zero_le_one

theorem eligible_of_keep (h : keep C K R n ω e ≠ 0) : Eligible C K n ω.1 e :=
  of_not_not fun he => h (ite_eq_right he)

variable [Fintype E]

theorem measurable_keep (C K R : ℝ) (n : Flow (Side E)) (e : E) :
    Measurable (fun ω : World N V E m => keep C K R n ω e) := by
  classical
  refine Measurable.ite ?_ ((Clip.continuous_weight R (Fill.indices {e})).measurable.comp
    measurable_snd) measurable_const
  simp only [Eligible, Fill.InBall, Set.ofPred_and, Set.ofPred_forall]
  exact ((MeasurableSet.iInter fun p => measurableSet_le (by fun_prop) measurable_const).inter
    (measurableSet_le (by fun_prop) measurable_const)).inter
    (MeasurableSet.iInter fun _ => measurableSet_le measurable_const measurable_const)

variable [DecidableEq E]

theorem prob_nonneg (C K R : ℝ) (n : Flow (Side E)) (ω : World N V E m) (I : Finset E) :
    0 ≤ prob C K R n ω I := by
  refine prod_nonneg fun e _ => ?_
  split
  · exact sub_nonneg.mpr (keep_le_one _ _ _ _ _ _)
  exact keep_nonneg _ _ _ _ _ _

theorem prob_le_one (C K R : ℝ) (n : Flow (Side E)) (ω : World N V E m) (I : Finset E) :
    prob C K R n ω I ≤ 1 := by
  refine prod_le_one₀ (fun e _ => ?_) (fun e _ => ?_)
  · split
    · exact sub_nonneg.mpr (keep_le_one _ _ _ _ _ _)
    exact keep_nonneg _ _ _ _ _ _
  split
  · exact sub_le_self _ (keep_nonneg _ _ _ _ _ _)
  exact keep_le_one _ _ _ _ _ _

theorem measurable_prob (C K R : ℝ) (n : Flow (Side E)) (I : Finset E) :
    Measurable (fun ω : World N V E m => prob C K R n ω I) := by
  refine Finset.measurable_fun_prod _ fun e _ => ?_
  by_cases he : e ∈ I
  · simp only [ite_eq_left he]
    exact measurable_const.sub (measurable_keep C K R n e)
  simp only [ite_eq_right he]
  exact measurable_keep C K R n e

theorem keep_ne_zero (h : prob C K R n ω I ≠ 0) (he : e ∉ I) :
    keep C K R n ω e ≠ 0 := by
  intro hz
  exact h (Finset.prod_eq_zero (mem_univ e) (by rw [ite_eq_right he,hz]))

theorem keep_of_prob (h : prob C K R n ω I ≠ 0) : Fill.Keep C I ω.1 :=
  fun _ he => (eligible_of_keep (keep_ne_zero h he)).1.1

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Label
end
