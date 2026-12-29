module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Budget
import Mathlib.Tactic.Linarith

/-! The remaining local loop comparison is separated from the common
choice of the angular exponent and the time estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed

open MeasureTheory Real Filter Set
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open scoped Topology

open StatisticalMechanics
open NonGaussian (betaChi)
open Plane (entropy)
open Solo (signal q)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {α p x : ℝ}

variable {S : Finset Sweep.Site → ℝ}

def Table (S : Finset Sweep.Site → ℝ) (α p z : ℝ) : Prop :=
  ∀ᶠ k in atTop, ∃ A : ℝ, ∀ᶠ t in atTop,
    |Window.table (potential S α p) z k t| ≤ A

theorem aperture_limit (z : ℝ) : Tendsto (Window.aperture z) atTop atBot := by
  refine tendsto_atBot.2 fun b => ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((z-b)/16))] with i hi
  unfold Window.aperture
  linarith only [hi]

theorem ready (hν : IsFreeBoundaryState betaChi ν) (ha : α ∈ Ioo (0:ℝ) (1/64)) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ p₀ ≤ 1/384 ∧ ∀ p ∈ Ioc (0:ℝ) p₀,
    ∀ᶠ x in atBot, Cost (entropy ν) p x →
      ∃ A : ℝ, ∀ᶠ t in atTop, |potential (entropy ν) α p (t,x)| ≤ A := by
  obtain ⟨p₀,h₀,h₁,h⟩ := support_small hν ha.1 ha.2
  refine ⟨p₀,h₀,h₁,?_⟩
  intro p hp
  filter_upwards [h p hp,tendsto_exp_atBot.eventually
    (gt_mem_nhds (show (0:ℝ) < 1/16 by norm_num))] with x hs hx
  intro hc
  obtain ⟨A,_,hb⟩ := of_cost hν ha.1 hp.1 hx.le hs hc
  exact ⟨A,hb⟩

theorem table_of_cost (hν : IsFreeBoundaryState betaChi ν) (ha : α ∈ Ioo (0:ℝ) (1/64)) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ p₀ ≤ 1/384 ∧ ∀ p ∈ Ioc (0:ℝ) p₀,
    (∀ᶠ x in atBot, Cost (entropy ν) p x) → ∀ z : ℝ, Table (entropy ν) α p z := by
  obtain ⟨p₀,h₀,h₁,h⟩ := ready hν ha
  exact ⟨p₀,h₀,h₁,fun p hp hc z =>
    (aperture_limit z).eventually (hc.mp (h p hp))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed
end
