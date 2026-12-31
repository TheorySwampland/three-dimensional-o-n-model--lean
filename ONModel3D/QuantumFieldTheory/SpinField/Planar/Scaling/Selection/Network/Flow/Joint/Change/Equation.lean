module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Column
import Mathlib.Tactic.NormNum

/-! Read the column and inverse powers in the solution of the
implicit equation. The projection is the original fixed left inverse. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change

open Flow.Frame (functional)
open Filter
open scoped Topology

variable {κ τ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {N : Tuning κ} {r : ℕ} {F : Frame κ} {o : F.Tables} {V : Family → ℝ}
    (s : F.Solvable τ N r o V) (u : Wide)

def solution (y : Table.Map F.Tone) : Column (Fin r → ℝ) (τ → ℝ) :=
  ((s.equationAt u).solution y).2.1

def power (y : Table.Map F.Tone) := carry F.long ((s.equationAt u).period y)

theorem solution_analytic :
    AnalyticAt ℝ (solution s u) (F.slice o u.width) :=
  analyticAt_fst.comp (analyticAt_snd.comp (s.equationAt u).analytic)

variable {s} (d : s.PeriodData)
include d

theorem solution_base : solution s u (F.slice o u.width) = d.column := by
  rw [solution,Chart.Equation.at_base,(d.formulas u).1]

theorem power_base : power s u (F.slice o u.width) = 1 := by
  rw [power,d.period_zero,carry_zero]

theorem power_analytic : AnalyticAt ℝ (power s u) (F.slice o u.width) :=
  (carry_analytic F.long).comp_of_eq (s.equationAt u).period_analytic (d.period_zero u)

theorem power_small : |(1/2:ℝ)| * ‖power s u (F.slice o u.width)‖ < 1 := by
  have hm : ‖(1 : (Fin r → ℝ) →L[ℝ] Fin r → ℝ)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  rw [power_base u d,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  exact (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 1/2)).trans_lt (by norm_num)

theorem satisfies : ∀ᶠ y in 𝓝 (F.slice o u.width),
    solution s u y = functional r (s.rates u y)
      (Flow.spread (solution s u y) (powers (1/2) (power s u y))) ∧
    d.project.comp (solution s u y) = 1 := by
  obtain ⟨_,hm,hr,hl⟩ := d.formulas u
  filter_upwards [(s.equationAt u).satisfies] with y hy
  rw [Function.comp_apply,hm,hr,Prod.mk.injEq,Prod.mk.injEq] at hy
  refine ⟨?_,hy.2.2⟩
  rw [power,Chart.Equation.period,Function.comp_apply,hl,← hy.1]
  exact sub_eq_zero.mp hy.2.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change
end
