module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect.Local
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Continue
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Continue.Analytic
import Mathlib.Analysis.Analytic.Uniqueness

/-! Continue an individual inversion test in the separated locus,
including its dependence on the angular directions. This applies
to linear combinations of real magnetic words. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect

open FirstZero.Ball (Away)
open QFTInfra.Foundation Filter
open UniqueCFT.Kelvin (positions)
open scoped Topology

variable {n : ℕ} {Δ : ℝ} {F : Config 2 n → ℝ}

theorem Local.everywhere (h : Local Δ F)
    (ha : ∀ x, Function.Injective x → AnalyticAt ℝ F x)
    {x : Config 2 n} (hx : Function.Injective x) (hz : Away x) :
    F (positions x) = FirstZero.Ball.weight Δ x * F x := by
  obtain ⟨z, hi, hw, he⟩ := h
  let U := {y : Config 2 n | Function.Injective y ∧ Away y}
  have h₁ : AnalyticOnNhd ℝ (F ∘ positions) U :=
    fun y hy => (ha _ (injective hy.1)).comp (FirstZero.Ball.analytic_positions hy.2)
  have h₂ : AnalyticOnNhd ℝ (fun y => FirstZero.Ball.weight Δ y * F y) U :=
    fun y hy => (FirstZero.Ball.analytic_weight Δ hy.2).mul (ha y hy.1)
  exact h₁.eqOn_of_preconnected_of_eventuallyEq h₂ (FirstZero.Ball.preconnected_away n)
    (show z ∈ U from ⟨hi, hw⟩) he (show x ∈ U from ⟨hx, hz⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect
