module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial.Balance

/-! The total pairing cost is controlled by the cost of decided and postponed sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial

open MeasureTheory Moderate Moderate.Sweep Scan
open scoped Classical

variable {T C : Type} [Fintype T] [DecidableEq T] {R m : ℕ}

variable {V : Test T C R m} {ω : Tape T R} {z : Sample T C}

variable [DecidableEq C] {D : Data (Vertex T) C} {h K : ℝ} {d : Index T R m}

namespace Field

variable (B : Field V)

theorem net_le (hV : V.Valid) (hD : D.Valid) (hE : V.Estimate D h K) (ω : Tape T R) :
    ∑ d, B.net D ω d ≤
      4 / h * (∑ x, ∫ z, V.baseCost ω D x z ∂D.law) +
      8 / h * (∑ i, ∫ z, V.meanCost ω D i z ∂D.law) +
      ∑ i, V.payment ω D K i := by
  have hf (i) : ∑ k, B.net D ω (start i k) ≤ 4 / h * (∫ z, V.meanCost ω D i z ∂D.law)
      + V.payment ω D K i :=
    (B.first_only hV hD ω (Sum.inlₗ i)).trans (sub_le_iff_le_add.mpr (B.early_le hV hD hE ω i))
  let l (x : T) := Fintype.equivFin (Vertex T) (.inr x)
  have hl (x) : ∑ k, B.net D ω (last (l x) k) ≤ 4 / h * ∫ z, V.reserve ω D x z ∂D.law :=
    (B.first_only hV hD ω (Sum.inrₗ (l x))).trans (sub_le_iff_le_add.mpr
      (B.late_le hV hD hE ω (l x) x (by simp [l,vertex])))
  rw [total_slots]
  refine (add_le_add (Finset.sum_le_sum fun i _ => hf i)
    (add_le_add (Finset.sum_nonpos fun x _ => B.main_nonpos hV hD ω x)
      (Finset.sum_le_sum fun x _ => hl x))).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,← Finset.mul_sum,Test.sum_reserve hV hD]
  ring

theorem net_avg (hV : V.Valid) (hD : D.Valid) (hE : V.Estimate D h K) :
    ∑ ω, pathMass V.plan.p ω * ∑ d, B.net D ω d ≤ V.fee D h K := by
  have hm := pathMass_nonneg (fun j => (hV.plan.1 j).le) hV.plan.2.1 (T:=T)
  refine (Finset.sum_le_sum fun ω _ =>
    mul_le_mul_of_nonneg_left (B.net_le hV hD hE ω) (hm ω)).trans_eq ?_
  unfold Test.fee Test.budget
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← add_assoc]
  simp only [mul_add,Finset.sum_add_distrib]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_comm (γ := Tape T R)]
  exact Finset.sum_congr rfl fun i _ => Test.sum_payment hV D K i

theorem pair_le (hV : V.Valid) (hD : D.Valid) (hE : V.Estimate D h K) :
    (∑ ω, pathMass V.plan.p ω * ∫ z, V.guess ω z *
      readings D (V.scheme ω) (B.w ω) (B.w' ω) z ∂D.law) ≤
    V.fee D h K + 1/4 * ∑ ω, pathMass V.plan.p ω *
      energy D (V.scheme ω) (B.w ω) (B.w' ω) := by
  rw [B.pairing_eq hV hD, ← sub_le_iff_le_add]
  refine le_trans (le_of_eq ?_) (B.net_avg hV hD hE)
  simp only [net,Finset.sum_sub_distrib,← Finset.mul_sum,mul_sub,
    mul_left_comm (pathMass _ _) (1/4 : ℝ),energy,power,energyAt]

end Field

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial
end
