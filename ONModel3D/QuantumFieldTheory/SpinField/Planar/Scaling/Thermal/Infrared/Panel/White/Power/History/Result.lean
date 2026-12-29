module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.History.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Price.Expectation

/-! The exact-angle prediction before thinning is controlled by the
true final stopped table, with a single power loss on every strip. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid

open Finset MeasureTheory StatisticalMechanics PhaseDiagram Filter
open Equator.Window.Ramp (Gap)
open Equator.Window.Ramp.Budget
open Equator.Window.Ramp.Budget.Plan.Scale (epsilon margin)
open Stress.Fixed.Gap.Report (Test)
local notation "Ω" => SpinConfiguration 2

theorem stopped (ht : Current.BoundedTwist) {α : ℝ} (ha : 0 < α) {J : ℕ}
    (hh : 0 < Plan.Scale.step J) (C : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ᶠ N : ℝ in atTop, ∀ {b : Length.Band} {R : ℕ} (t : Grid (XY.freeState b) R N),
        t.α = α → t.C = C → t.J = J → (R:ℝ)*m b ≤ 1 → t.Bounded ∧
        ∀ (g : Gap 0 R ∅), 1/g.width ≤ N^t.β →
        ∀ (P : Finset Site), Disjoint P g.band → ∀ (f : Ω → ℝ), Test f 1 →
          DependsOn f (P : Set Site) →
          let U := t.U g ∅
          (∫ ω, Energy.benefit (XY.freeState b).toMeasure (t.A U ω) f ∂(t.law U).toMeasure) ≤
            t.earned U f t.f + A*N^(-epsilon α) := by
  obtain ⟨K,_,h₁⟩ := local_grid ht
  obtain ⟨A,hA,h₂⟩ := eventual_debit ha C J K
  refine ⟨J*(A+117649*J+343:ℝ),by positivity,?_⟩
  filter_upwards [exchange ht ha hh 4,h₂] with N he hd b R t hα hC hJ hm
  obtain ⟨hb,hx⟩ := he b R t hα hJ hm
  refine ⟨hb,?_⟩
  intro g hw P hP f hf hF U
  have hU : U ⊆ move 0 (box (2*R)) := Geometry.core_cover g ∅ t.w
  have h := t.sum_pass (K := K) hU hb hf (fun i hi ω =>
    h₁ t hm hb hx ω i hi P f hf hF (fun a =>
      hP.mono_right ((t.parent_middle g hw hi ω a).trans g.middle_band))) hA
    (fun i hi => by
      rw [hα]
      exact hd R _ t hα hC hJ U 0 i hi hU)
  rwa [hα,hJ] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid
