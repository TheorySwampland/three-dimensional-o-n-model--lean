module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Window.Unit

/-! A pointwise quadratic inequality gives an overlap estimate
for a trial vector against its conditional projection. The comparison
uses the actual vacuum and has no additive defect. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs.Window

open Split (Mask Core Base Outer separate paste radial density rim trial readings actual)
open Cross.Plane (State value agrees)

variable {n : ℕ} (S : Mask h) (hn : h ≤ n)

variable (g : Test (Patch n)) (hg : ∀ q, 0 < g q)

theorem young {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (x : ℝ) :
    2 * (a*x) ≤ a*x * (b*x) + a/b := by
  field_simp
  nlinarith only [mul_nonneg ha (sq_nonneg (b*x-1))]

include hg in
theorem weighted :
    2 * ⟪vector h g,origin⟫_ℝ ≤
      ⟪vector h g,vector h (compressed S hn g)⟫_ℝ + 1 := by
  let z := vector h g
  let w := vector h (compressed S hn g)
  let U := observable (adjust S hn g hg)
  have ha : (∫ σ, U σ ∂vacuum) = 1 := adjust_unit S hn g hg
  have hz := Cross.Plane.square z
  have hw := Cross.Plane.square w
  rw [Disk.pairing,Disk.pairing]
  conv_rhs => rhs; rw [← ha]
  change _ ≤ (∫ σ, (value z * value w) σ ∂vacuum) + ∫ σ, U σ ∂vacuum
  rw [← integral_add (hz.integrable_mul hw)
    (Wall.integrable U),← integral_const_mul]
  refine integral_mono_ae ((hz.integrable_mul (Cross.Plane.square origin)).const_mul 2)
    ((hz.integrable_mul hw).add (Wall.integrable U)) ?_
  filter_upwards [Split.trial_value (h := h) (on_plane g),
    Split.trial_value (h := h) (on_plane (compressed S hn g)),
    (agrees origin).symm.trans Gibbs.constant] with σ hg' hf ho
  change 2 * (value z σ * value origin σ) ≤ value z σ * value w σ + U σ
  change value z σ = _ at hg'
  change value w σ = _ at hf
  rw [hg',hf,ho,mul_one,Pi.mul_apply,Pi.mul_apply]
  exact young (hg (coord n σ)).le (compressed_positive S hn g hg (coord n σ)) _

end Gibbs.Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
