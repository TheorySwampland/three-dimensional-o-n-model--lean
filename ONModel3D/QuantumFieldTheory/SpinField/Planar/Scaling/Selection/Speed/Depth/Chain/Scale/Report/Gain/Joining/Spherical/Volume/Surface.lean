module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Integral
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! Surface volume is the pushforward of the cubic conformal density. Changing the pole does not change this measure, even for sets meeting both poles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

variable {z w : Space} {r s d : ℝ}

def jac (x : Point 2) : ℝ≥0∞ := ENNReal.ofReal (unit x ^ 3)

def surface (z : Space) := (volume.withDensity jac).map (chart z)

theorem surface_apply (z : Space) {E : Set Space} (hE : MeasurableSet E) :
    surface z E = ∫⁻ x in chart z ⁻¹' E, jac x := by
  rw [surface,Measure.map_apply (chart_continuous z).measurable hE,
    withDensity_apply _ ((chart_continuous z).measurable hE)]

theorem domain_ae (z w : Space) : ∀ᵐ x ∂volume, x ∈ openDomain z w := by
  rw [ae_iff]
  have hs : Set.Subsingleton {x | x ∉ openDomain z w} := by
    intro x hx y hy
    exact chart_inj z ((not_ne_iff.mp hx).trans (not_ne_iff.mp hy).symm)
  exact hs.countable.measure_zero _

theorem change_image (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (E : Set Space) :
    change z w '' (openDomain z w ∩ chart z ⁻¹' E) = openDomain w z ∩ chart w ⁻¹' E := by
  ext y
  constructor
  · rintro ⟨x,⟨hx,h⟩,rfl⟩
    exact ⟨change_mem hz hw hx,show chart w (change z w x) ∈ E by rw [chart_change hz hw hx]; exact h⟩
  rintro ⟨hy,h⟩
  refine ⟨change w z y,⟨change_mem hw hz hy,?_⟩,change_inverse hw hz hy⟩
  rw [mem_preimage,chart_change hw hz hy]
  exact h

theorem chart_apply (z w : Space) {E : Set Space} (hE : MeasurableSet E) :
    surface z E = ∫⁻ x in openDomain z w ∩ chart z ⁻¹' E, jac x := by
  rw [surface_apply z hE]
  have he : chart z ⁻¹' E =ᵐ[volume] openDomain z w ∩ chart z ⁻¹' E := by
    filter_upwards [domain_ae z w] with x hx
    exact ⟨fun h => ⟨hx,h⟩,And.right⟩
  rw [Measure.restrict_congr_set he]

theorem surface_eq (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) : surface z = surface w := by
  ext E hE
  rw [chart_apply z w hE,chart_apply w z hE,← change_image hz hw E,
    lintegral_change hz hw ((domain_open z w).measurableSet.inter
      ((chart_continuous z).measurable hE)) inter_subset_left]
  apply lintegral_congr
  intro x
  rw [jac,jac,← ENNReal.ofReal_mul (by have := unit_pos x; have := unit_pos (change z w x); positivity),
    ← mul_pow,div_mul_cancel₀ _ (unit_pos _).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
