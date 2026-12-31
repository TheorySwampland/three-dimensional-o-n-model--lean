module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Initial.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Report

/-! A comparison uses a stopped alphabet, a common private
postprocessing and a list of omitted factors in the numerator.
All three may be chosen separately for each set of reports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open StatisticalMechanics MeasureTheory
open UniqueCFT.Report (Law)
open Raw (Tilt Weight)
open Real (exp)

variable {Λ : Finset Site} {W Ω Y : Type} [MeasurableSpace W] [MeasurableSpace Ω]
    [MeasurableSpace Y] {w : Weight Λ W} [IsProbabilityMeasure w.law] {a b : ℝ}
    {t : Tilt (Pattern 2 Λ × W) a b} {ν : Measure Ω}
    {u : Pattern 2 Λ × W → Y} {v : Ω → Y} {χ : ℝ}

structure Comparison (w : Weight Λ W) [IsProbabilityMeasure w.law]
    (t : Tilt (Pattern 2 Λ × W) a b) (ν : Measure Ω)
    (u : Pattern 2 Λ × W → Y) (v : Ω → Y) (χ : ℝ) where
  lower : ℝ
  upper : ℝ
  retained : Tilt (Pattern 2 Λ × W) lower upper
  I : Type
  cells : Finset I
  factor : I → Pattern 2 Λ × W → ℝ
  rate : ℝ
  nonneg : 0 ≤ rate
  removed : Removed retained t cells factor rate
  X : Type
  [finite : Fintype X]
  p : Law X
  q : Law X
  common : Process p q (retained.weight w).law ν u v
  ε : ℝ
  small : 0 ≤ ε
  table : Weighted (ratio w retained t) p q ε χ

attribute [local instance] Comparison.finite

namespace Comparison

variable (h : Comparison w t ν u v χ)

def total := exp (h.rate*h.cells.card) * (1+h.ε)

def error := exp (h.rate*h.cells.card) - 1 + h.ε

theorem powered (hχ : χ ≤ 1) (hu : Measurable u)
    (g : Y → ℝ) (hg : Bounded g) :
    (∫ x, g (u x) ∂(t.weight w).law) ≤ h.total * (∫ x, g (v x) ∂ν)^χ :=
  h.removed.compare h.common hu (fun _ hf => h.table.power h.small hχ hf) g hg

theorem close (hχ : 0 ≤ χ) (hu : Measurable u)
    (g : Y → ℝ) (hg : Bounded g) :
    (∫ x, g (v x) ∂ν) ≤ (∫ x, g (u x) ∂(t.weight w).law) + h.error := by
  refine h.removed.close h.common hu (fun f hf => ?_) h.nonneg g hg
  have hb := h.table.close h.small hχ f hf
  rw [abs_sub_comm] at hb
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans hb)

end Comparison

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
