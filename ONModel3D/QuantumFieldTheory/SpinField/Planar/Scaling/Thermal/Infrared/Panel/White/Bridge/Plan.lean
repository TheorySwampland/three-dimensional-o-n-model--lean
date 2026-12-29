module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Margin
import Mathlib.Tactic.Linarith

/-! Select a public plan before the two panels. The same set of
sampled sites works for both directions, uniformly over the
finite thermal interval. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge

open MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Window.Ramp (Gap ball ratio ball_mono)
open Equator.Window.Ramp.Budget
open Equator.Window.Ramp.Budget.Plan (Reserve)
open Equator.Window.Ramp.Budget.Plan.Scale (step epsilon)

variable {α C : ℝ} {J : ℕ}

theorem plans (ht : Current.BoundedTwist) (ha : 0 < α) (ha' : α ≤ 1/8)
    (hc : ∀ (β : Length.Band) (R : ℕ), (R:ℝ)*m β ≤ 1 →
      Power.Row (XY.freeState β) α C R)
    (hh : 0 < Plan.Scale.step J) (hf : Plan.Scale.step J ≤ epsilon α) (a : Reserve α J) (k : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ (β : Length.Band) (R i : ℕ),
      (R:ℝ)*m β ≤ 1 → ratio R i = N →
      ∃ t : Power.Grid (XY.freeState β) R N, t.r = 2^i ∧ t.α = α ∧ t.C = C ∧
        t.β = a.β ∧ t.J = J ∧
        ∀ g : Gap 0 R ∅, 1/g.width ≤ N^a.γ → g.Q ⊆ ball 0 R 2 →
          Avoids β (t.law (t.U g ∅)) (t.A (t.U g ∅)) g.P g.Q N k := by
  filter_upwards [record ht ha ha' hf a k,Power.grids hh hf ha a.pos a.tiny C]
    with N hr hg β R i hm hi
  obtain ⟨t,hα,hC,hβ,hJ,ht⟩ := hg R (2^i) _ (hc β R hm) (one_le_pow₀ one_le_two)
    (by simpa only [Nat.cast_pow,Nat.cast_two,ratio] using hi)
  exact ⟨t,ht,hα,hC,hβ,hJ,fun g => hr β t g hm ht hα hJ⟩

theorem separator (ht : Current.BoundedTwist) :
    ∃ α C : ℝ, 0 < α ∧ α ≤ 1/8 ∧ 1 ≤ C ∧ ∀ J : ℕ, 0 < Plan.Scale.step J →
      Plan.Scale.step J ≤ epsilon α → ∀ (a : Reserve α J) (d : ℕ), 1 ≤ d →
      ∀ᶠ N : ℝ in atTop, ∀ (β : Length.Band) (R i : ℕ),
        (R:ℝ)*m β ≤ 1 → ratio R i = N →
        ∃ t : Power.Grid (XY.freeState β) R N,
          t.r = 2^i ∧ t.α = α ∧ t.C = C ∧ t.β = a.β ∧ t.J = J ∧
          ∀ g : Gap 0 R ∅, 1/g.width ≤ N^a.γ → g.Q ⊆ ball 0 R 2 →
            Covers β R (N^d) N (t.law (t.U g ∅)) (t.A (t.U g ∅)) g.P g.Q := by
  obtain ⟨α,C,ha,ha',hC,h⟩ := Power.rows_of_current ht
  refine ⟨α,C,ha,ha',hC,?_⟩
  intro J hh hf a d hd
  obtain ⟨k,hk⟩ := uniform ht d hd
  filter_upwards [hk, plans ht ha ha' (C := C) (fun β => h β β.property) hh hf a k]
    with N hn hp β R i hm hi
  obtain ⟨t,h₀,h₁,h₂,h₃,h₄,hh⟩ := hp β R i hm hi
  refine ⟨t,h₀,h₁,h₂,h₃,h₄,?_⟩
  intro g hg hq
  have he := t.size.exact_radius
  have hr : t.r ≤ R := Nat.cast_le.mp
    ((le_mul_of_one_le_right (Nat.cast_nonneg t.r) t.size.one).trans he.ge)
  have hw : 1/g.width ≤ N^t.β := by
    rw [h₃]
    exact hg.trans (Real.rpow_le_rpow_of_exponent_le t.size.one a.order)
  exact hn β R t.r hm t.size.positive hr (he.trans (mul_comm ..)).le
    (g.inside.trans (ball_mono (g.lt.le.trans g.two))) hq _ _ (t.clear g hw) (hh g hg hq)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge
