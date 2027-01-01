module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Projected
import Mathlib.Analysis.Analytic.Constructions

/-! Finite mode sums give a neighborhood of analyticity independent of the incoming alphabet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report.Step

open Network Network.Flow Filter Finset
open Flow.Slot (Mass)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

variable {κ A Θ : Type} [Fintype A] [Fintype Θ] {F : Network.Flow.Frame κ} {u Δ σ : ℝ} {m : ℕ}
local notation "X" => Table.Map F.Tone
local notation "W" => Mass F u
local notation "Y" => (A → W)
variable (S : Step F u Δ σ m A Θ)
local notation "Sites" => Active m S.r

def RegularAt (x : X) : Prop :=
  AnalyticAt ℝ (S.op.scalar S.mark) x ∧
    ∀ (s : Active m S.r) (j : Fin s.val.card → Mode A) (i : Fin s.val.card) (b : Bool),
      AnalyticAt ℝ (S.op.part S.mark (S.depth s j i) (j i) b) x

theorem regular_near : ∀ᶠ x in 𝓝 S.op.base, S.RegularAt x := by
  refine (S.op.analytic_scalar S.mark).eventually_analyticAt.and ?_
  exact eventually_all.mpr fun s => eventually_all.mpr fun j => eventually_all.mpr fun i =>
    eventually_all.mpr fun b => (S.op.analytic_part S.mark _ _ _).eventually_analyticAt

variable {S} {x : Table.Map F.Tone}

theorem RegularAt.collect (h : S.RegularAt x) {Z : X → ℝ × Y}
    (hz : AnalyticAt ℝ Z x) (d : Bool) :
    AnalyticAt ℝ (fun y => S.collect d y (Z y)) x := by
  refine AnalyticAt.pi fun c => ?_
  unfold Step.collect
  refine Finset.analyticAt_fun_sum _ fun θ _ => Finset.analyticAt_fun_sum _ fun s _ =>
    Finset.analyticAt_fun_sum _ fun j _ => Finset.analyticAt_fun_sum _ fun b _ => ?_
  by_cases hb : principal b = d
  · simp only [portion,ite_eq_left hb,term]
    have hc : AnalyticAt ℝ (fun _ : X => S.weights.coefficient c θ s.val j) x :=
      analyticAt_const
    refine hc.smul ((S.layout s j).analytic_product S.η S.protect S.region.small
      (p := fun i y => S.op.part S.mark (S.depth s j i) (j i) (b i) y (Z y)) ?_)
    exact fun i => analytic_apply (h.2 _ _ _ _) hz
  simp only [portion,ite_eq_right hb]
  exact analyticAt_const

theorem RegularAt.action (h : S.RegularAt x) (P : Y →L[ℝ] Y) (U : Y) :
    AnalyticAt ℝ (fun y => S.action P y U) x := by
  have ha := analytic_apply h.1 (analyticAt_const (v := U))
  exact (P.analyticAt _).comp ((h.collect (ha.prod analyticAt_const) true).add
    (h.collect (ha.prod analyticAt_const) false))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report.Step
end
