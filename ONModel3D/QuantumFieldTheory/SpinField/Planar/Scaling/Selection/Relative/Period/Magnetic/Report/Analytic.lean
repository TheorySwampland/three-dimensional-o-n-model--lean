module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Step
import Mathlib.Analysis.Analytic.Constructions

/-! Analyticity of the finite local update and of the two parts
used in the scalar comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report.Step

open Network Network.Flow
open Flow.Slot (Mass)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Packing (Grid)
open Finset
open scoped Classical

variable {κ A Θ : Type} [Fintype A] [Fintype Θ] {F : Frame κ} {u Δ σ : ℝ} {m : ℕ}
local notation "X" => Table.Map F.Tone
local notation "W" => Mass F u
local notation "Y" => (A → W)
variable (S : Step F u Δ σ m A Θ)
local notation "Sites" => Active m S.r
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {o : E} {x : E → Table.Map F.Tone} {z : E → ℝ × (A → Mass F u)}
    (hx : AnalyticAt ℝ x o) (he : x o = S.op.base)

include hx he

theorem analytic_term (hz : AnalyticAt ℝ z o) (c : A) (θ : Θ) (s : Sites)
    (j : Fin s.val.card → Mode A) (b : Fin s.val.card → Bool) :
    AnalyticAt ℝ (fun y => S.term (x y) (z y) c θ s j b) o := by
  unfold term
  have hc : AnalyticAt ℝ (fun _ : E => S.weights.coefficient c θ s.val j) o := analyticAt_const
  refine hc.smul ((S.layout s j).analytic_product S.η S.protect S.region.small
    (p := fun i y => S.op.part S.mark (S.depth s j i) (j i) (b i) (x y) (z y)) ?_)
  intro i
  exact analytic_apply ((S.op.analytic_part S.mark _ _ _).comp_of_eq hx he) hz

theorem analytic_collect (hz : AnalyticAt ℝ z o) (d : Bool) :
    AnalyticAt ℝ (fun y => S.collect d (x y) (z y)) o := by
  refine AnalyticAt.pi fun c => ?_
  unfold collect
  refine Finset.analyticAt_fun_sum _ fun θ _ => Finset.analyticAt_fun_sum _ fun s _ =>
    Finset.analyticAt_fun_sum _ fun j _ => Finset.analyticAt_fun_sum _ fun b _ => ?_
  by_cases h : principal b = d
  · simp only [portion,ite_eq_left h]
    exact S.analytic_term hx he hz c θ s j b
  simp only [portion,ite_eq_right h]
  exact analyticAt_const

theorem analytic_leading {a : E → ℝ} (ha : AnalyticAt ℝ a o) :
    AnalyticAt ℝ (fun y => S.leading (x y) (a y)) o :=
  S.analytic_collect hx he (ha.prod analyticAt_const) true

theorem analytic_update {U : E → A → Mass F u} (hU : AnalyticAt ℝ U o) :
    AnalyticAt ℝ (fun y => S.update (x y) (U y)) o := by
  have ha := analytic_apply ((S.op.analytic_scalar S.mark).comp_of_eq hx he) hU
  exact (S.analytic_leading hx he ha).add (S.analytic_collect hx he (ha.prod hU) false)

omit hx he in
theorem analytic_at (U : Y) :
    AnalyticAt ℝ (fun p : X × Y => S.update p.1 p.2) (S.op.base,U) :=
  S.analytic_update ((ContinuousLinearMap.fst ℝ X Y).analyticAt _) rfl
    ((ContinuousLinearMap.snd ℝ X Y).analyticAt _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report.Step
end
