module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Geometric
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Doubling
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Selection
import Mathlib.Tactic

/-! Upper pressure comparisons suffice to determine the leading magnetization at the precision needed for radial reweighting. -/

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

theorem Anchor.cube (hN : 2 ≤ N.val) (hβ : 0 < β) (hρ : 0 < ρ)
    (hm : 0 < spontaneousMagnetization N β) (hδ : 0 < δ) (hd : δ < 1)
    (he : Estimate N β ρ (spontaneousMagnetization N β) 1 (lower δ) (upper δ))
    (h₁ : Excess.High N β ρ (spontaneousMagnetization N β) (fun L => upper δ L / 4))
    (h₂ : Excess.High N β ρ (spontaneousMagnetization N β) (fun L => upper δ L / 2)) :
    Anchor N β ρ (spontaneousMagnetization N β) 1 (lower δ) (upper δ) := by
  have hi := he.high_magnetic (Span.standard hδ hd) hN hβ hρ hm
  refine geometric (q := (2:ℝ)^(1-δ)) (fun L => mul_pos (width_pos L) (Excess.lower_pos δ L))
    ?_ (Real.one_lt_rpow (by norm_num) (sub_pos.mpr hd)) hi (he.doubling hρ hm hδ hd h₁ h₂)
  intro L
  rw [width_weight,width_weight,Excess.twice_val, Real.mul_rpow (by norm_num) (width_pos L).le]

structure Data (N : ℕ+) (β ρ m δ : ℝ) (r : ℕ) [NeZero r] : Prop where
  estimate : Estimate N β ρ m r (lower δ) (upper δ)
  unit : Estimate N β ρ m 1 (lower δ) (upper δ)
  high : High N β ρ m r (upper δ)
  twice : High N β ρ m r (fun L => 2 * upper δ L)
  quarter : Excess.High N β ρ m (fun L => upper δ L / 4)
  half : Excess.High N β ρ m (fun L => upper δ L / 2)

theorem Data.anchor (h : Data N β ρ (spontaneousMagnetization N β) δ r)
    (hN : 2 ≤ N.val) (hβ : 0 < β) (hρ : 0 < ρ)
    (hm : 0 < spontaneousMagnetization N β) (hδ : 0 < δ) (hd : δ < 1) :
    Anchor N β ρ (spontaneousMagnetization N β) r (lower δ) (upper δ) :=
  (Anchor.cube hN hβ hρ hm hδ hd h.unit h.quarter h.half).of_cube hρ hm
    (Span.standard hδ hd) (Excess.upper_pos δ) h.unit h.estimate h.high h.twice

theorem Data.bias (h : Data N β ρ (spontaneousMagnetization N β) δ r)
    (hN : 2 ≤ N.val) (hβ : 0 < β) (hρ : 0 < ρ)
    (hm : 0 < spontaneousMagnetization N β) (hδ : 0 < δ) (hd : δ < 1) :
    Tendsto (fun L => (L.val : ℝ) * lower δ L *
      ((∫ σ, ‖PhaseDiagram.torusMean σ‖^2 ∂ensemble N L β ρ
        (spontaneousMagnetization N β) r (lower δ L)) - spontaneousMagnetization N β ^ 2))
      widths (𝓝 0) :=
  h.estimate.bias hρ hm (Span.standard hδ hd) (h.anchor hN hβ hρ hm hδ hd)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
