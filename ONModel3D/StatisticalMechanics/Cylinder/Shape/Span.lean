module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Window
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Regular
import Mathlib.Tactic

/-! Endpoint scales and the magnetization comparison at the upper end of the integration window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
  (fieldLaw fieldFactor total)
open FixedCenter.Large (prismMap)

variable {N L : ℕ+} {β ρ m : ℝ} {r : ℕ} [NeZero r]
variable {a b : ℕ+ → ℝ}

structure Span (a b : ℕ+ → ℝ) : Prop where
  small : Tendsto a widths (𝓝[>] 0)
  large : Tendsto (fun L => (L.val : ℝ) * a L) widths atTop
  far : Tendsto b widths atTop
  product : ∀ᶠ L in widths, a L * b L ≤ 1

def magnetic (N L : ℕ+) (β ρ m : ℝ) (r : ℕ) [NeZero r] (t : ℝ) :=
  ∫ σ, PhaseDiagram.torusMean σ 0 ∂ensemble N L β ρ m r t

def Anchor (N : ℕ+) (β ρ m : ℝ) (r : ℕ) [NeZero r] (a b : ℕ+ → ℝ) : Prop :=
  Tendsto (fun L => (L.val : ℝ) * a L * (magnetic N L β ρ m r (b L) - m)) widths (𝓝 0)

theorem Span.positive (h : Span a b) :
    ∀ᶠ L in widths, 0 < a L ∧ a L < 1 ∧ 1 < b L := by
  have h₀ := tendsto_nhdsWithin_iff.mp h.small
  filter_upwards [h₀.2,h₀.1.eventually_lt_const zero_lt_one,h.far.eventually_gt_atTop 1]
    with L h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

theorem Span.left (h : Span a b) : Tendsto a widths (𝓝 0) :=
  (tendsto_nhdsWithin_iff.mp h.small).1

theorem Span.ratio (h : Span a b) : Tendsto (fun L => a L / b L) widths (𝓝 0) :=
  h.left.div_atTop h.far

theorem Estimate.uniform (he : Estimate N β ρ m r a b) (hs : Span a b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L in widths, ∀ t ∈ Set.Icc (a L) (b L),
      |residual N L β ρ m r t| ≤ ε := by
  filter_upwards [he ε hε, hs.positive] with L h hL t ht
  have hd : 1 ≤ b L ^ 2 := one_le_pow₀ hL.2.2.le
  have hb := hL.2.2
  exact (le_mul_of_one_le_left (abs_nonneg _) hd).trans
    (h t ⟨ht.1, ht.2.trans (by linarith only [hb])⟩)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
