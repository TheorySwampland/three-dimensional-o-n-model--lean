module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Tail

/-! Recovery of rows in the full interval by their endpoints past its final step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open MeasureTheory Report Ladder Endpoint Finset Matrix


open Schatten (norm frozen cut lift Below Kernel raise held live halted Rough)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w : ℝ} {K J R : ℕ}

namespace Board

variable {P : Board μ s w R K J} {S : Low.Stop P.T} {act : ℕ → Record K → Prop}

open Walk (Entry)
open scoped Classical

namespace Segment

variable {I I' : Mark R} {β : ℝ} {Y : Type} [Fintype Y] [DecidableEq Y]
  {U : Segment P act I β Y} {D : Set (Entry ↥(slab s w R))}

theorem Covers.scalar (h : U.Covers D) (k : Fin K) (ξ : Record K)
    (f : Entry ↥(slab s w R) → ℝ) (he : ¬ live act k ξ → ∀ x, f x = 0) :
    (∑ a, if select D U.start U.stop (k,a) ∧ k.val < Report.final a then
        (P.coeff I a * f (Report.table a))^2 else 0) ≤
    4 * ∑ a, if (live act k ξ ∧ U.start ≤ k.val ∧ k.val ≤ U.stop) ∧ k.val < Report.final a then
        (U.row a * f (Report.table a))^2 else 0 := by
  by_cases h₁ : live act k ξ
  · by_cases h₂ : U.start ≤ k.val
    · by_cases h₃ : k.val ≤ U.stop
      · have h₄ := Deficit.One.tail_le P.site P.m J P.Λ (I.label s w) D f k.isLt U.stop_le
          (h.stay k h₂ h₃)
        refine le_trans (le_of_eq ?_) (h₄.trans_eq ?_)
        · refine sum_congr rfl fun a _ => ?_
          simp only [select,h₂,h₃,true_and]
          exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
        · rw [h.weight]
          refine congrArg ((4:ℝ) * ·) (sum_congr rfl fun a _ => ?_)
          simp only [restrict,h₁,h₂,h₃,true_and]
          by_cases ha : a ∈ Deficit.One.rear K J D (U.stop+1)
          · rw [ite_eq_left ha,ite_eq_left (h₃.trans_lt ha.2),ite_eq_left ha]
            rfl
          · rw [ite_eq_right ha,ite_eq_right ha]
            split_ifs <;> simp
      · simp [select,h₃]
    · simp [select,h₂]
  · simp [h₁,he h₁]

theorem Covers.restore (h : U.Covers D) (hs : AtStop (P := P) S act) (I' : Mark R) (ξ : Record K) :
    norm 4 (Schatten.rows (select D U.start U.stop) (P.noise I I' (S.time ξ) ξ)) ≤
      2 * norm 4 (U.noise I' ξ) := by
  rw [← hs.stack_eq,← show √(4:ℝ) = 2 from by norm_num]
  refine Schatten.norm_le_of_values (by norm_num) (by norm_num) fun z => ?_
  rw [Row.dot_self,Row.dot_self,Fintype.sum_prod_type,Fintype.sum_prod_type,mul_sum]
  refine sum_le_sum fun k _ => ?_
  simp only [noise,P.masked]
  refine (h.scalar k ξ (P.read I' k (held (live act) P.H k ξ) z) (fun hk x => ?_)).trans_eq ?_
  · rw [Schatten.held_off hk]
    simp [read]
  · refine congrArg ((4:ℝ) * ·) (sum_congr rfl fun a _ => ?_)
    split_ifs <;> rfl

end Segment
end Board

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end
