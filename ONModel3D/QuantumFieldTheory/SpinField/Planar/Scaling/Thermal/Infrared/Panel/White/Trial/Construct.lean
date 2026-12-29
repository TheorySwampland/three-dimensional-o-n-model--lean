module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Trial.Replace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Trial
import Mathlib.Tactic.Linarith

/-! The public plan, the private stopping rules, and the deterministic
strip give the same trial for both directions of prediction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White

open MeasureTheory StatisticalMechanics PhaseDiagram Filter
open Equator.Window.Ramp (Gap)
open Equator.Window.Ramp.Budget
open Equator.Window.Ramp.Budget.Plan.Scale (epsilon epsilon_pos step_exists)

namespace Trials

private theorem away {R : ℕ} (g : Gap 0 R ∅) {P : Finset Site}
    (h : P = g.P ∨ P = g.Q) : Disjoint P g.band := by
  rcases h with rfl | rfl
  · exact Finset.sdiff_disjoint.symm.mono_left g.inside
  · exact g.outside.mono_right Finset.sdiff_subset

/-- All exponents are chosen before the row and the pair of source panels. -/
theorem construct (ht : Current.BoundedTwist) :
    ∃ (p : ℕ) (ξ : ℝ), 2 ≤ p ∧ 0 < ξ ∧ ξ ≤ 1 ∧ 1 ≤ ξ*p ∧ Trials p ξ := by
  obtain ⟨α,C,ha,ha',_,hrow⟩ := Power.rows_of_current ht
  obtain ⟨J,hh,hfine⟩ := step_exists (epsilon_pos ha)
  obtain ⟨a,_⟩ := Plan.reserve ha hh zero_lt_one
  obtain ⟨p,hp,hp'⟩ := degree a
  refine ⟨p,a.γ/8,by omega,div_pos a.width (by norm_num),
    by linarith only [a.order,a.small],hp',?_⟩
  intro k
  have h := Bridge.plans ht ha ha' (C := C) (fun b => hrow b b.property) hh hfine a k
  filter_upwards [h,replace ht ha hh C a p hp] with N h₁ h₂ b R i hm hi _ g hQ hg
  obtain ⟨t,_,hα,hC,hβ,hJ,hs⟩ := h₁ b R i hm hi
  have hγ := gate a t.size.base hg
  have hw : 1/g.width ≤ N^t.β := by
    rw [hβ]
    exact hγ.trans (Real.rpow_le_rpow_of_exponent_le t.size.one a.order)
  exact ⟨t,hw,hs g hγ hQ,fun P hP => h₂ t hα hC hJ hm g hw P (away g hP)⟩

end Trials

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White
