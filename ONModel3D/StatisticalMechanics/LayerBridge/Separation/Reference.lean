module

public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Sample
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-! A reference law from the original projection and a normalized angular
density, os/vector/bridge.md, lines 21–34 and 61. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation

open Filter MeasureTheory PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Activation (Record pr continuous_pr)
open Amplitude (alignedExterior inside updateSample)
open Patch (sampleTest continuous_sampleTest)

variable {N : ℕ+}

structure AngleLaw (i j : Fin N) (D : Finset Site) where
  density : Record i j → C(↥D → Circle, ℝ)
  continuous : Continuous density
  pos : ∀ U z, 0 < density U z
  one : ∀ U, (∫ z, density U z ∂XY.product (↥D)) = 1

namespace AngleLaw

variable {i j : Fin N} {D : Finset Site} (P : AngleLaw i j D)

theorem continuous_inner (hij : i ≠ j) (H : C(SpinConfiguration N, ℝ)) :
    Continuous (fun U => ∫ z, sampleTest hij D H U z * P.density U z ∂XY.product (↥D)) := by
  have hs := ((continuous_sampleTest hij D H).comp
    (continuous_fst (X := Record i j) (Y := ↥D → Circle))).eval continuous_snd
  have hd := (P.continuous.comp
    (continuous_fst (X := Record i j) (Y := ↥D → Circle))).eval continuous_snd
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := XY.product (↥D))
      (f := fun U z => sampleTest hij D H U z * P.density U z) (hs.mul hd) isCompact_univ

def jointDensity : C(SpinConfiguration N × (↥D → Circle), ℝ) :=
  ⟨fun p => P.density (pr i j p.1) p.2,
    (P.continuous.comp ((continuous_pr i j).comp continuous_fst)).eval continuous_snd⟩

theorem jointDensity_pos (p : SpinConfiguration N × (↥D → Circle)) :
    0 < P.jointDensity p := P.pos _ _

def joint (μ : ProbabilityMeasure (SpinConfiguration N)) :
    ProbabilityMeasure (SpinConfiguration N × (↥D → Circle)) :=
  ⟨(μ.toMeasure.prod (XY.product (↥D))).withDensity (fun p => ENNReal.ofReal (P.jointDensity p)),
    by
      constructor
      have hi : Integrable P.jointDensity (μ.toMeasure.prod (XY.product (↥D))) :=
        P.jointDensity.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
      have hp : 0 ≤ᵐ[μ.toMeasure.prod (XY.product (↥D))] P.jointDensity :=
        Eventually.of_forall fun p => (P.jointDensity_pos p).le
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hi hp, integral_prod _ hi]
      simp [jointDensity, P.one]⟩

def assemble (hij : i ≠ j) (D : Finset Site) :
    C(SpinConfiguration N × (↥D → Circle), SpinConfiguration N) := by
  let U (p : SpinConfiguration N × (↥D → Circle)) := pr i j p.1
  refine ⟨fun p => updateSample hij (alignedExterior hij (U p)) (inside D (U p)) p.2, ?_⟩
  have hu : Continuous U := (continuous_pr i j).comp continuous_fst
  have he := (Amplitude.continuous_alignedExterior hij).comp hu
  have hp := (Charge.continuous_joined (↥D) hij).comp
    (((Amplitude.continuous_inside i j D).comp hu).prodMk continuous_snd)
  exact (continuous_fillRegion D).comp (he.prodMk hp)

def update (hij : i ≠ j) (μ : ProbabilityMeasure (SpinConfiguration N)) :
    ProbabilityMeasure (SpinConfiguration N) :=
  (P.joint μ).map (assemble hij D)

theorem integral_update (hij : i ≠ j) (μ : ProbabilityMeasure (SpinConfiguration N))
    (H : C(SpinConfiguration N, ℝ)) :
    (∫ σ, H σ ∂(P.update hij μ).toMeasure) =
      ∫ σ, ∫ z, sampleTest hij D H (pr i j σ) z * P.density (pr i j σ) z
        ∂XY.product (↥D) ∂μ.toMeasure := by
  rw [update, ProbabilityMeasure.toMeasure_map,
    integral_map (assemble hij D).continuous.aemeasurable H.continuous.aestronglyMeasurable]
  change (∫ p, H (assemble hij D p) ∂(μ.toMeasure.prod (XY.product (↥D))).withDensity
    (fun p => ENNReal.ofReal (P.jointDensity p))) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    P.jointDensity.continuous.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hi := ((H.continuous.comp (assemble hij D).continuous).fun_mul
    P.jointDensity.continuous).integrable_of_hasCompactSupport
    (μ := μ.toMeasure.prod (XY.product (↥D))) (.of_compactSpace _)
  refine Eq.trans ?_ (integral_prod _ hi)
  apply integral_congr_ae
  filter_upwards with p
  dsimp only [Function.comp_apply]
  rw [ENNReal.toReal_ofReal (P.jointDensity_pos p).le, smul_eq_mul, mul_comm]

end AngleLaw
end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation
end
end
