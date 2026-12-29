module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Law
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Reflection.Chart

/-! Reflection positivity in the unit sphere for every conformal cluster
law. The joint law of the windows and their inversions is transported
to a half-space, where it is the limit of lattice reflections. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere

open MeasureTheory Critical Scaling StatisticalMechanics
open NonGaussian (betaChi)
open Stress.Multiple.Expansion.Window (kelvin kelvin_acts)
open Reflection

private def double {I : Type} [Fintype I] (j : I → Fin 2) (f g : I → RealTest)
    {F : (I → ℝ) → ℝ} (hF : Continuous F) : Row where
  index := I ⊕ I
  color := Sum.elim j j
  test := Sum.elim f g
  rule x := F (fun i => x (.inl i)) * F (fun i => x (.inr i))
  continuous :=
    (hF.comp (continuous_pi fun _ => continuous_apply _)).mul
      (hF.comp (continuous_pi fun _ => continuous_apply _))

/-- All windows move by the same chart, with their law unchanged. -/
private theorem transport {μ : FieldLaw 2} {Δ : ℝ} (hc : Stress.ConformalLaw μ Δ)
    {X : Row} (hx : X.good) (hp : ∀ i, -axis ∉ tsupport ⇑(X.test i)) :
    (∫ ω, X.apply ω ∂μ.toMeasure) = ∫ ω, (X.map (chart Δ)).apply ω ∂μ.toMeasure := by
  have hg : (X.move Δ one axis).good := fun i => shifted_good Δ (hx i).1 (hp i)
  exact Row.integral_of_distribution
    ((Row.distribution_move hc hx.compact one axis).trans
      ((Row.distribution_invert hc hg).trans
        (Row.distribution_move hc (hg.invert Δ).compact one (-half))))

theorem positive {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {S : LatticeFamily} {p : RealTest} {μ : FieldLaw 2} {Δ : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hμ : μ ∈ clusterLaws ν S p) (hc : Stress.ConformalLaw μ Δ) :
    Positive μ Δ := by
  have _ := hp
  intro I _ j f F hf hF hb
  have hn (i : I) : -axis ∉ tsupport ⇑(f i) := fun h => ((hf i).2 _ h).ne radius_axis
  have he := transport hc (X := double j f (kelvin Δ ∘ f) hF)
    (by
      rintro (i | i)
      · exact (hf i).1
      exact (kelvin_acts Δ).good (hf i).1)
    (by
      rintro (i | i)
      · exact hn i
      exact kelvin_pole (hf i).1 (hn i))
  have hm : chart Δ ∘ (kelvin Δ ∘ f) = Collision.Mirror.reflect 0 ∘ (chart Δ ∘ f) :=
    funext fun i => chart_kelvin (hf i).1 (hn i)
  change (∫ ω, observe j f F ω * observe j (kelvin Δ ∘ f) F ω ∂μ.toMeasure) =
    ∫ ω, observe j (chart Δ ∘ f) F ω * observe j (chart Δ ∘ (kelvin Δ ∘ f)) F ω ∂μ.toMeasure at he
  rw [he, hm]
  obtain ⟨a, _, ht⟩ := hμ
  exact limit_nonneg hν hS ht j (fun i => chart_ahead (hf i).1.1 (hf i).2) hF hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere
