module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Assembly.Factor

/-! The amplified conditional angular comparison at each fixed vector of total squared radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Assembly

open MeasureTheory Filter
open Outer (Table)
open Schedule (size level width cutoff factor copies)
open Exchange (Cost)
open Closure (p slack power)
open scoped Topology

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {P : Table N V E} {D F C CL t : ℝ} {d : V → ℝ}


variable {A : Cost N D}

def Inside (A : Cost N D) (F C CL B : ℝ) : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (P : Table N V E)
    {t : ℝ} {l : ℕ}, Valid D F CL C t → Network P.u P.v P.J D → (∀ e, |P.s e| ≤ t) →
    Closure.scale l t ≤ 1 → ∀ d, Split.Box d →
    Split.avg d (P.positive d) (Exchange.high P.u P.v P.J P.s l) ≤
      Split.avg d (P.negative d) (A.replacement P.u P.v P.J P.s l t) +
        (slack * P.angular (Prism.raised P.s l) d +
        B * ((1+|Real.log t|) * copies t * size t ^ 4) * Expense.amount P F D t d)

theorem inside (A : Cost N D) (hD : 0 ≤ D) (hCL : 1 ≤ CL) (hC : 0 < C) (F : ℝ) :
    ∃ B : ℝ, 0 < B ∧ Inside A F C CL B := by
  obtain ⟨B,hB,h⟩ := Target.bound A (zero_lt_one.trans_le hCL)
  have hmul := zero_lt_one.trans_le (multiple_one hD hCL hC)
  refine ⟨B * multiple D CL C,by positivity,?_⟩
  intro V E _ _ _ P t l hv hn hs hl d hd
  obtain ⟨π,hπ⟩ := hv P l hn hd hs
  have hy := hπ.plan.nonneg
  let Z := multiple D CL C * copies t * size t ^ 4 * Expense.amount P F D t d
  have hyz : Expense.amount P F D t d ≤ Z :=
    le_mul_of_one_le_left hy (dominates hD hCL hC hπ.plan.pos)
  have hh := h (l := l) P hπ.plan hs hl hyz
    (hπ.work_integral.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (beats hD hCL hC t) hy)))
    hπ.price_integral
  apply hh.trans_eq
  exact congrArg (_ + ·) (congrArg (_ + ·) (show B * (1+|Real.log t|) * Z =
    B * multiple D CL C * ((1+|Real.log t|) * copies t * size t ^ 4) * Expense.amount P F D t d
      by unfold Z; ring))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Assembly
end
