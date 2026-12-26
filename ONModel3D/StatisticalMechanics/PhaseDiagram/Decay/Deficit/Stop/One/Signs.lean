module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Masked

/-! Expressing the square sum of separated increments using bounded order and time
multipliers. The signs can be chosen deterministically by the parallelogram law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One

open Finset Endpoint
open Ladder.Insert (Scale)
open scoped Classical

variable {ι V E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
  [DecidableEq V] {K J m : ℕ} {site : Fin K → V} {Λ : Scale V}

omit [Fintype ι] in
theorem signs (s : Finset ι) (v : ι → E) :
    ∃ z : ι → ℝ, (∀ i, |z i| ≤ 1) ∧ ∑ i ∈ s, ‖v i‖^2 ≤ ‖∑ i ∈ s, z i • v i‖^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨z,hz,h⟩ := ih
    let u := ∑ a ∈ s, z a • v a
    have h₁ : ∃ w : ℝ, |w| ≤ 1 ∧ ‖u‖ ^ 2 + ‖v i‖ ^ 2 ≤ ‖u + w • v i‖^2 := by
      rcases le_total (‖u - v i‖^2) (‖u + v i‖^2) with h₁ | h₁
      · refine ⟨1,by norm_num,?_⟩
        rw [one_smul]
        linarith only [h₁,parallelogram_law_with_norm ℝ u (v i)]
      · refine ⟨-1,by norm_num,?_⟩
        rw [neg_one_smul,← sub_eq_add_neg]
        linarith only [h₁,parallelogram_law_with_norm ℝ u (v i)]
    obtain ⟨w,hw,h₁⟩ := h₁
    refine ⟨Function.update z i w,fun a => ?_,?_⟩
    · by_cases ha : a = i
      · simpa [ha] using hw
      · simpa [ha] using hz a
    · have h₂ : ∑ a ∈ s, Function.update z i w a • v a = u :=
        sum_congr rfl fun a ha => by rw [Function.update_of_ne (by rintro rfl; contradiction)]
      rw [sum_insert hi,sum_insert hi,Function.update_self,h₂,add_comm (w • _),add_comm (‖v i‖^2)]
      exact (add_le_add h le_rfl).trans h₁

namespace Panel

variable (P : Panel site m J Λ ι)

/-- Which tagged interval of order r contains the report. -/
def during (i : ι) (k : Fin K) (r : ℕ) :=
  P.order i = r ∧ P.lo i ≤ k.val ∧ k.val < P.hi i

omit [Fintype ι] in
theorem during_unique {i j : ι} {k : Fin K} {r : ℕ}
    (hi : P.during i k r) (hj : P.during j k r) : i = j :=
  P.unique i j _ (hi.1.trans hj.1.symm) hi.2.1 hi.2.2 hj.2.1 hj.2.2

def mask (z : ι → ℝ) (hz : ∀ i, |z i| ≤ 1) : Mask K where
  val k r := ∑ i, if P.during i k r then z i else 0
  le k r := by
    by_cases h : ∃ i, P.during i k r
    · obtain ⟨i,hi⟩ := h
      rw [sum_eq_single_of_mem i (mem_univ _),ite_eq_left hi]
      · exact hz i
      · exact fun j _ he => ite_eq_right fun hj => he (P.during_unique hj hi)
    · rw [sum_eq_zero fun i _ => ite_eq_right fun hi => h ⟨i,hi⟩]
      norm_num

end Panel

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
