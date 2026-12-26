module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Entropy
import Mathlib.Tactic

/-! Convergence of the whole-volume squared mean in the vanishing lower field. -/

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
open Excess (upper lower)
variable {δ : ℝ}
open Real
open PhaseDiagram (torusMean)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation (continuous_total)
open Cylinder.Typical (moment)

theorem Span.length (hs : Span a b) (hN : 2 ≤ N.val) (hβ : 0 < β)
    (hρ : 0 < ρ) (hm : 0 < m) (r : ℕ) [NeZero r] :
    Tendsto (fun L => ∫ σ, ‖torusMean σ‖^2 ∂ensemble N L β ρ m r (a L))
      widths (𝓝 (spontaneousMagnetization N β ^ 2)) := by
  let s (L : ℕ+) := (L.val:ℝ) * √(a L)
  have hl := tendsto_PNat_val_atTop_atTop.mono_left widths_le
  have hv := hs.left.sqrt
  rw [Real.sqrt_zero] at hv
  have ht : Tendsto (fun L => |s L| / (L.val:ℝ)) widths (𝓝 0) := by
    refine hv.congr fun L => ?_
    have hh := width_pos L
    dsimp only [s]
    rw [abs_of_nonneg (by positivity), mul_div_cancel_left₀ _ hh.ne']
  have hu : Tendsto (fun L => |-s L| / (L.val:ℝ)) widths (𝓝 0) := by
    simpa only [abs_neg] using ht
  have h₁ := Cylinder.Typical.moment_limit (L := fun L => L) (s := s)
    hN hβ (NeZero.pos r) hl even ht
  have h₂ := Cylinder.Typical.moment_limit (L := fun L => L) (s := fun L => -s L)
    hN hβ (NeZero.pos r) hl even hu
  have hw := hv.const_mul (2 * drive ρ m r)
  rw [mul_zero] at hw
  have hupp := h₁.add hw
  have hlow := h₂.sub hw
  rw [add_zero] at hupp
  rw [sub_zero] at hlow
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp
    (hs.positive.mono fun L h => (moment_sandwich N L β hρ hm r h.1).1)
    (hs.positive.mono fun L h => (moment_sandwich N L β hρ hm r h.1).2)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
