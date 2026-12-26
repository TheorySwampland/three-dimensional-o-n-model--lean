module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Label.Basic
import Mathlib.Tactic

/-! Sum the Bernoulli label weights over all marked sets. Restricting one
edge to be marked gives its conditional marking probability. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Label

open MeasureTheory ProbabilityTheory Finset Filter Four.Stream
open Leaf (Side)
open Five.Angular (Flow)
open scoped Topology

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ b C K R A : ℝ}
variable {n : Flow (Side E)} {I : Finset E} {e : E} {ω x y : World N V E m}

variable [Fintype E] [DecidableEq E]

theorem selection (f g : E → ℝ) :
    (∑ I : Finset E, ∏ e, if e ∈ I then f e else g e) = ∏ e, (f e + g e) := by
  rw [Fintype.prod_add]
  refine sum_congr rfl fun I _ => ?_
  rw [prod_ite,filter_mem_eq_inter,univ_inter,← sdiff_eq_filter,compl_eq_univ_sdiff]

theorem sum_prob (C K R : ℝ) (n : Flow (Side E)) (ω : World N V E m) :
    ∑ I, prob C K R n ω I = 1 := by
  rw [show (fun I => prob C K R n ω I) =
      (fun I => ∏ e, if e ∈ I then 1-keep C K R n ω e else keep C K R n ω e) from rfl,
    selection]
  exact prod_eq_one (fun _ _ => sub_add_cancel _ _)

theorem sum_mem (C K R : ℝ) (n : Flow (Side E)) (ω : World N V E m) (e : E) :
    (∑ I, if e ∈ I then prob C K R n ω I else 0) = 1 - keep C K R n ω e := by
  let p := keep C K R n ω
  let g (a : E) := if a = e then 0 else p a
  refine Eq.trans ?_ ((selection (fun a => 1-p a) g).trans ?_)
  · refine sum_congr rfl fun I _ => ?_
    by_cases he : e ∈ I
    · rw [ite_eq_left he]
      refine prod_congr rfl fun a _ => ?_
      by_cases ha : a = e
      · subst a
        simp [he,p]
      simp [g,ha,p]
    rw [ite_eq_right he]
    exact (prod_eq_zero (mem_univ e) (by simp [he,g])).symm
  rw [prod_eq_single e]
  · simp [g,p]
  · intro a _ ha
    simp [g,ha]
  simp

theorem sum_card (C K R : ℝ) (n : Flow (Side E)) (ω : World N V E m) :
    (∑ I : Finset E, prob C K R n ω I * (I.card:ℝ)) = ∑ e, (1-keep C K R n ω e) := by
  have he (I : Finset E) : prob C K R n ω I * (I.card:ℝ) =
      ∑ e, if e ∈ I then prob C K R n ω I else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_comm]
  simp only [he]
  rw [sum_comm]
  exact sum_congr rfl fun e _ => sum_mem _ _ _ _ _ e

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Label
end
