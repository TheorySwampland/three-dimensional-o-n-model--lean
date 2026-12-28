module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Solve
import Mathlib.Analysis.Analytic.Linear

/-! Fix the analytic branch of the full response equations once, then identify it on each measured visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart

open Filter Asymptotics Meet Selection.Path Selection.Path.Series
open scoped Topology

variable {X V G D F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {o : V}

/-- Include the measured table as an unchanged component of the unknown
when the equations themselves depend on that table. The last projection
returns the difference of the period matrix from the identity. -/
structure Equation (o : V) (G D F : Type*)
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  base : D
  map : D → F
  rhs : V → F
  last : D →L[ℝ] G →L[ℝ] G
  linear : D ≃L[ℝ] F
  system : AnalyticAt ℝ map base
  data : AnalyticAt ℝ rhs o
  regular : fderiv ℝ map base = linear.toContinuousLinearMap
  fixed : rhs o = map base

namespace Equation

variable [CompleteSpace D] (e : Equation o G D F)

theorem solvable : ∃ f : V → D, AnalyticAt ℝ f o ∧ f o = e.base ∧
    e.map ∘ f =ᶠ[𝓝 o] e.rhs := by
  obtain ⟨g,hg,h₀,_,hr⟩ := Move.inverse_field e.system e.regular
  have he := e.fixed
  rw [← he] at hg h₀ hr
  exact ⟨g ∘ e.rhs,hg.comp e.data,h₀,hr.comp_tendsto e.data.continuousAt⟩

def solution : V → D := e.solvable.choose

def period : V → G →L[ℝ] G := e.last ∘ e.solution

theorem analytic : AnalyticAt ℝ e.solution o := e.solvable.choose_spec.1

theorem at_base : e.solution o = e.base := e.solvable.choose_spec.2.1

theorem satisfies : e.map ∘ e.solution =ᶠ[𝓝 o] e.rhs := e.solvable.choose_spec.2.2

theorem period_analytic : AnalyticAt ℝ e.period o := (e.last.analyticAt _).comp e.analytic

variable [CompleteSpace G] {l : Filter ℕ} {w : ℕ → ℝ}
    {u : Family ℕ X X} {R : Family ℕ X (X →L[ℝ] G)}
    {raw : Family ℕ X V} {m : FormalMultilinearSeries ℝ V (G →L[ℝ] G)}

/-- Test the original equations on the actual truncated rows. The projected
insertion after one step is compared in the new base, before cancellation. -/
structure Sample (l : Filter ℕ) (w : ℕ → ℝ) (raw : Family ℕ X V)
    (u : Family ℕ X X) (R : Family ℕ X (X →L[ℝ] G)) where
  rows : Family ℕ X D
  lhs : Family ℕ X F
  rhs : Family ℕ X F
  bounded : BoundedCoeff l rows
  initial : Tendsto (fun n => origin (rows n)) l (𝓝 e.base)
  system : Move.Evaluates l w rows e.map lhs
  data : Move.Evaluates l w raw e.rhs rhs
  residual : Modulo l w u lhs rhs
  insertion : Close l w ((identity ℕ X G + Move.read e.last rows) ⋄ R)
    (Move.transfer (fun n => R (n+1)) u ⋄ (identity ℕ X X + Secant.derivative u))

theorem measured (s : e.Sample l w raw u R) (hm : HasFPowerSeriesAt e.period m o)
    (hp : BoundedCoeff l raw) (ho : Tendsto (fun n => origin (raw n)) l (𝓝 o))
    (hw : PositiveScale l w) (h₀ : (fun n => origin (u n)) =O[l] w)
    (hu : BoundedCoeff l u) (hR : BoundedCoeff l R)
    (hR' : BoundedCoeff l (fun n => R (n+1)))
    (ht : Move.Translates l w (fun n => origin (u n)) R (fun n => R (n+1))) :
    Modulo l w u (R ⋄ (identity ℕ X X + Secant.derivative u))
      ((identity ℕ X G + Move.atTable m o raw) ⋄ R) :=
  Move.period_of_branch e.last e.system e.regular e.data e.analytic e.at_base e.satisfies
    hm s.bounded hp s.initial ho hw h₀ s.system s.data s.residual hR hR' hu ht
    s.insertion (Close.refl _)

end Equation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart
end
