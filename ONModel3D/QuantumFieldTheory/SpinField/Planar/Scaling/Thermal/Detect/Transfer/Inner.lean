module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Inner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Transfer.Triangle

import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis
import MaximalCorrelation.Covariance
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Transfer.Translate

/-! The Cauchy estimate for the mirror pairing of a row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect

open Stress Stress.Fixed Stress.Fixed.Shell
open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection IsLocalL2)

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

theorem mirror_pair_le (hν : Row β ν) (hX : Measurable X)
    (hx : MemLp X 2 ν.toMeasure) (hs : DependsOn X (box r : Set Site))
    (hY : Measurable Y) (hy : MemLp Y 2 ν.toMeasure) (ht : DependsOn Y (box r : Set Site))
    (hr : r ≤ s) :
    (∫ σ, X σ * Y (σ ∘ axisReflection 2 (2 * s)) ∂ν.toMeasure) ≤
      mirror ν X s * mirror ν Y s := by
  let θ := fun σ : SpinConfiguration 2 => σ ∘ axisReflection 2 (2 * s)
  have hp : MeasurePreserving θ ν.toMeasure ν.toMeasure := by
    simpa only [Normal.axis_mirror] using
      (Normal.axis 2).mirror_preserving hν.reflected (2 * s)
  have hinv (σ) : θ (θ σ) = σ := by
    funext u
    dsimp only [θ, Function.comp_apply]
    rw [← Normal.axis_mirror, Normal.mirror_mirror]
  have hw : (∫ σ, Y σ * X (θ σ) ∂ν.toMeasure) =
      ∫ σ, X σ * Y (θ σ) ∂ν.toMeasure := by
    have hv : Measurable (fun σ => X σ * Y (θ σ)) := hX.mul (hY.comp hp.measurable)
    rw [← Construction.Transfer.invariant hp hv]
    refine integral_congr_ae ?_
    filter_upwards with σ
    rw [hinv, mul_comm]
  have ha : IsLocalL2 ν.toMeasure (box r : Set Site) X := ⟨hX, hx, hs⟩
  have hb : IsLocalL2 ν.toMeasure (box r : Set Site) Y := ⟨hY, hy, ht⟩
  have hc := ha.add hb
  have hX' : MemLp (fun σ => X (θ σ)) 2 ν.toMeasure := hx.comp_measurePreserving hp
  have hY' : MemLp (fun σ => Y (θ σ)) 2 ν.toMeasure := hy.comp_measurePreserving hp
  have hh := pow_le_pow_left₀ (mirror_nonneg ..) (mirror_add_le hν hX hx hs hY hy ht hr) 2
  rw [add_sq, mirror_sq hν hc.measurable hc.memLp hc.dependsOn hr,
    mirror_sq hν hX hx hs hr, mirror_sq hν hY hy ht hr] at hh
  have he : (∫ σ, (X + Y) σ * (X + Y) (θ σ) ∂ν.toMeasure) =
      (∫ σ, X σ * X (θ σ) ∂ν.toMeasure) + 2 * (∫ σ, X σ * Y (θ σ) ∂ν.toMeasure) +
      ∫ σ, Y σ * Y (θ σ) ∂ν.toMeasure := by
    simp only [Pi.add_apply, add_mul]
    simp only [mul_add]
    erw [integral_add ((hx.integrable_mul hX').add (hx.integrable_mul hY'))
      ((hy.integrable_mul hX').add (hy.integrable_mul hY')),
      integral_add (hx.integrable_mul hX') (hx.integrable_mul hY'),
      integral_add (hy.integrable_mul hX') (hy.integrable_mul hY')]
    simp only [Pi.mul_apply]
    rw [hw]
    ring
  erw [he] at hh
  change (∫ σ, X σ * Y (θ σ) ∂ν.toMeasure) ≤ _
  linarith only [hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect
end
