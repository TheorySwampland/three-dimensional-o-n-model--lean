module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance.Table

/-! Long-step spatial differences of the centered conditional density.
Order zero gives the variation estimate for a single window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance

open MeasureTheory StatisticalMechanics PhaseDiagram
open LayerBridge.Surface
open Angle
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)

variable {ν μ : ProbabilityMeasure (SpinConfiguration 2)}
    {D C S : Finset Site} {β : ℝ} {σ τ : SpinConfiguration 2}
open Plan.Scale
open Smoothing (K mass w)

variable {b s n r d p : ℕ} {o : Site} {A M : ℝ}
open NonGaussian.Qualification (amplitude)

/-- First absolute moment of repeated differences along an arbitrary
lattice displacement. Both the support and the initial trial radius
are kept in the numerator. -/
def Long (ν : State) (b : ℕ) (C : ℝ) : Prop :=
  ∀ (o : Site) (r d s : ℕ), 1 ≤ r → 128 * r ≤ d → 64 * b * s ≤ d → ∀ u ∈ box s,
    (∫ a, |((fwdDiff u)^[b] (fun x => table ν r d o x a - 1)) 0|
      ∂(Collar.localLaw o d).toMeasure.prod (base ν (box r))) ≤
        C * (((r + b * s : ℕ) : ℝ) / d) ^ b * (amplitude ν d / amplitude ν r)

theorem Long.center (h : Long ν 0 A) (hν : IsFreeBoundaryState betaChi ν)
    (hr : 1 ≤ r) (hd : 128 * r ≤ d) (o : Site) :
    (∫ σ, variation.score betaChi ν (move o (box d)) (move o (box r)) σ
      ∂(Collar.localLaw o d).toMeasure) ≤ A * (amplitude ν d / amplitude ν r) := by
  have hc : Continuous fun a => |table ν r d o 0 a - 1| :=
    ((continuous_table _ _ _ _ _).sub continuous_const).abs
  have hz : (0 : Site) ∈ box 0 := by simp [box]; rfl
  have he := h o r d 0 hr hd (by simp) 0 hz
  simp only [Function.iterate_zero_apply, pow_zero, mul_one] at he
  rw [integral_prod _ (hc.integrable_of_hasCompactSupport (.of_compactSpace _))] at he
  simp_rw [← variation.moving_score hν]
  simpa only [table, Function.uncurry_apply_pair, add_zero, gap] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance
end
