module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Approximation.Membership
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Approximation.Moment
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Approximation.Along
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report.Commute
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report.Projection.Moment

/-! One polynomial complexity works for all bounded spin-odd, mirror-odd tests
on large cubes small compared with the correlation length. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic

open Filter MeasureTheory QuantumFieldTheory.SpinField.Planar
open Stress.Fixed Stress.Fixed.Construction.Displacement
open Scaling.Thermal
open Scaling.Thermal.Detect (Row)
open Detect.Displacement.Report (wall)

theorem spread_near {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (θ : ℝ), 0 < θ ∧ ∀ᶠ r : ℕ in atTop,
      ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Row β ν →
        (r : ℝ) * Scaling.Thermal.m β ≤ θ →
        ∀ X : Observable, Test r X → (∀ σ, |X σ| ≤ 1) →
          ∃ Y ∈ Fold.polynomial ν n (4*r), Test (3*(4*r)) Y ∧
            Detect.Displacement.Odd.moment β (17*r) (wall β (17*r) (X-Y)) ≤ δ^6 := by
  obtain ⟨n, θ, hθ, h⟩ := Detect.Approximation.near (le_refl 17) hδ
  refine ⟨n+n+(n+n), θ, hθ, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with r hr hr' β ν hν hw X hX hb
  obtain ⟨Y, hY, hy⟩ := hr β ν hν hw X ⟨hX.base.bounded.1, hb⟩ hX.base.support
  refine ⟨project Y, project_mem hY, project_test hY, ?_⟩
  have he := hX.base.bounded.sub (Report.Expansion.bounded hY)
  have hs : DependsOn (X - Y) (box (17*r) : Set Site) := fun σ τ hst => by
    rw [Pi.sub_apply, Pi.sub_apply, dependsOn_box_mono (by omega : r ≤ 17*r) hX.base.support hst,
      dependsOn_box_mono (by omega : 3*(4*r) ≤ 17*r) (Report.Expansion.properties hY).2 hst]
  rw [show X - project Y = project (X - Y) by rw [project_sub, project_fixed hX],
    wall_project he]
  exact (project_moment ((Detect.bounded_update he) _)
    (Detect.Displacement.Report.support he.1 (by omega) hs)).trans hy

theorem spread {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : Row β ν) (hm : Scaling.Thermal.m β = 0) : Spread β ν := by
  intro δ hδ
  obtain ⟨n, θ, hθ, h⟩ := spread_near hδ
  refine ⟨n, ?_⟩
  filter_upwards [h] with r hr
  exact hr β ν hν (by rw [hm, mul_zero]; exact hθ.le)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic
