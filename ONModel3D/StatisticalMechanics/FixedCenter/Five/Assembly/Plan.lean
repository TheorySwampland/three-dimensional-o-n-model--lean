module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Prepare.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Expense.Result

/-! Choose one finite conditional optimizer and pay its cost by the rotation estimate. -/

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


def Prepared (D F : ℝ) : Prop :=
  ∀ {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (P : Table N V E) {d : V → ℝ} {t : ℝ},
    Network P.u P.v P.J D → Split.Box d → 0 < t → t ≤ 1/2 → (∀ e, |P.s e| ≤ t) →
    D^2/2 ≤ (level t:ℝ) →
      ∃ π, Passage.Ready P.u P.v P.J P.s d D t (width t) (cutoff t) (Expense.amount P F D t d) π

theorem prepared (D : ℝ) : ∃ F : ℝ, 0 < F ∧ Prepared D F := by
  obtain ⟨F,hF,h⟩ := Prepare.ready D
  refine ⟨F,hF,?_⟩
  intro N V E _ _ _ P d t hn hd ht hu hs hK
  have ht' : t ≤ 1 := by linarith
  have hh := Schedule.cutoff_pos ht
  have hb := Schedule.cutoff_le ht ht'
  have ha := Outer.strong_pos ht
  have hk := Outer.threshold_pos ht
  have hc := Heat.regular_truncated hh
  obtain ⟨π,hπ,_⟩ := Path.ordered hd P.u P.v P.ferro P.s hc.convex
  refine ⟨π,h hn hd ht hu hs ((Schedule.le_cutoff ht ht').trans hb)
    (Schedule.width_le ht ht') hh hb (Schedule.factor_one ht ht') (Schedule.factor_scale ht ht')
    (Schedule.width_sq_le ht ht') (Schedule.cutoff_le_factor ht ht') hK hπ
    (div_nonneg (P.second_nonneg hn.nonneg ht hd) (sq_nonneg _)) ?_⟩
  rw [mul_div_cancel₀ _ (sq_pos_of_pos hh).ne']
  exact Path.cost_le hd hn ht' hs ha hk hc.contDiff.continuous
    (fun x _ => Heat.truncated_le_square hh x) hπ

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Assembly
end
