module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Flux.Triangle

/-! A rectangle form of the fundamental theorem of calculus. Derivatives
are taken with the other parameter held fixed, including at the ends. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Flux

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open Matrix


def square (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, f s t

def unit : Measure ℝ := volume.restrict (Set.Ioc 0 1)

private instance : IsFiniteMeasure unit :=
  isFiniteMeasure_restrict.mpr (measure_Ioc_lt_top.ne)

theorem square_integrable {f : ℝ → ℝ → ℝ} (hf : Continuous f.uncurry) :
    Integrable f.uncurry (unit.prod unit) := by
  rw [unit, Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

theorem square_eq {f : ℝ → ℝ → ℝ} (hf : Continuous f.uncurry) :
    square f = ∫ q, f.uncurry q ∂unit.prod unit := by
  rw [integral_prod _ (square_integrable hf)]
  simp only [square, intervalIntegral.integral_of_le zero_le_one]
  rfl

theorem square_sub {f g : ℝ → ℝ → ℝ} (hf : Continuous f.uncurry)
    (hg : Continuous g.uncurry) :
    square (fun s t => f s t - g s t) = square f - square g := by
  rw [square_eq (f := fun s t => f s t - g s t) (hf.sub hg),
    square_eq hf, square_eq hg, ← integral_sub (square_integrable hf) (square_integrable hg)]
  rfl

theorem square_swap {f : ℝ → ℝ → ℝ} (hf : Continuous f.uncurry) :
    square f = ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, f s t := by
  simp only [square, intervalIntegral.integral_of_le zero_le_one]
  exact integral_integral_swap (square_integrable hf)

theorem green {a b f g : ℝ → ℝ → ℝ} (hf : Continuous f.uncurry)
    (hg : Continuous g.uncurry) (ha : ∀ s t, HasDerivAt (fun u => a u t) (f s t) s)
    (hb : ∀ s t, HasDerivAt (fun u => b s u) (g s t) t) :
    square (fun s t => f s t - g s t) =
      (∫ t in (0 : ℝ)..1, a 1 t - a 0 t) - ∫ s in (0 : ℝ)..1, b s 1 - b s 0 := by
  have h₁ (t : ℝ) : (∫ s in (0 : ℝ)..1, f s t) = a 1 t - a 0 t :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => ha s t)
      ((hf.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
  have h₂ (s : ℝ) : (∫ t in (0 : ℝ)..1, g s t) = b s 1 - b s 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hb s t)
      ((hg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
  rw [square_sub hf hg, square_swap hf]
  simp only [square, h₁, h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Flux
end
