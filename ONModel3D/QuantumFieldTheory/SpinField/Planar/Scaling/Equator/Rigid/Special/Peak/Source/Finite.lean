module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Contact
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The same compensated integral reads the weak-source endpoint and
the variation of the pairing at every positive source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open scoped Topology

def sourceIntegral (U : ℝ) (K : ℝ → Point 2 → ℝ) (T : ℝ) : ℝ :=
  ∫ x, compensated U (K T) x

def variation (D : Point 2 → ℝ) (x : Point 2) : ℝ := -log (1 + quadratic x) * D x

variable {U η C : ℝ} {K D : ℝ → Point 2 → ℝ}

theorem compensated_integrable {f : Point 2 → ℝ} (hη : 0 < η) (hf : Measurable f)
    (hb : ∀ x ≠ 0, |f x - vacuum U x| ≤ C * contactWeight η (radius x)) :
    Integrable (compensated U f) := by
  refine ((vacuum_integrable U).norm.add ((integrable_majorant hη).const_mul C)).mono'
    (compensated_measurable hf U).aestronglyMeasurable ?_
  filter_upwards [Measure.ae_ne volume (0 : Point 2)] with x hx using compensated_bound (hb x hx)

theorem weak_source_limit (hη : 0 < η)
    (hm : ∀ᶠ T in 𝓝[>] (0 : ℝ), Measurable (K T))
    (hb : ∀ᶠ T in 𝓝[>] (0 : ℝ), ∀ x ≠ 0,
      |K T x - vacuum U x| ≤ C * contactWeight η (radius x))
    (hl : ∀ x ≠ 0, Tendsto (fun T => K T x) (𝓝[>] 0) (𝓝 (vacuum U x))) :
    Tendsto (sourceIntegral U K) (𝓝[>] 0) (𝓝 (π ^ 2 / 6 * U ^ 2)) := by
  rw [← vacuum_integral U]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => ‖compensated U (vacuum U) x‖ + C * majorant η x)
    (hm.mono fun _ h => (compensated_measurable h U).aestronglyMeasurable) ?_
    ((vacuum_integrable U).norm.add ((integrable_majorant hη).const_mul C)) ?_
  · filter_upwards [hb] with T hT
    filter_upwards [Measure.ae_ne volume (0 : Point 2)] with x hx using compensated_bound (hT x hx)
  · filter_upwards [Measure.ae_ne volume (0 : Point 2)] with x hx
    exact (tendsto_const_nhds (x := quadratic x * vacuum U x)).sub
      ((hl x hx).const_mul (log (1 + quadratic x)))

theorem variation_measurable {f : Point 2 → ℝ} (hf : Measurable f) :
    Measurable (variation f) :=
  ((measurable_const.add quadratic_measurable).log.neg).mul hf

theorem sourceIntegral_derivative {T : ℝ} {V : Set ℝ} (hV : V ∈ 𝓝 T)
    (hη : 0 < η) (hm : ∀ t ∈ V, Measurable (K t)) (hD : Measurable (D T))
    (hK : ∀ x ≠ 0, |K T x - vacuum U x| ≤ C * contactWeight η (radius x))
    (hb : ∀ t ∈ V, ∀ x ≠ 0, |D t x| ≤ C * contactWeight η (radius x))
    (hd : ∀ t ∈ V, ∀ x ≠ 0, HasDerivAt (fun u => K u x) (D t x) t) :
    Integrable (variation (D T)) ∧
      HasDerivAt (sourceIntegral U K) (∫ x, variation (D T) x) T := by
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun t => compensated U (K t)) (F' := fun t => variation (D t))
    (bound := fun x => C * majorant η x) hV ?_
    (compensated_integrable hη (hm T (mem_of_mem_nhds hV)) hK)
    (variation_measurable hD).aestronglyMeasurable ?_ ((integrable_majorant hη).const_mul C) ?_
  · filter_upwards [hV] with t ht using
      (compensated_measurable (hm t ht) U).aestronglyMeasurable
  · filter_upwards [Measure.ae_ne volume (0 : Point 2)] with x hx
    exact fun t ht => log_majorant (hb t ht x hx)
  · filter_upwards [Measure.ae_ne volume (0 : Point 2)] with x hx
    intro t ht
    unfold variation
    rw [neg_mul]
    exact ((hd t ht x hx).const_mul (log (1 + quadratic x))).const_sub
      (quadratic x * vacuum U x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source
end
