module

public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Transfer
public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Sample
import ONModel3D.StatisticalMechanics.LayerBridge.Jensen

/-! Average the conditional entropy test over the projection. Jensen's
inequality for the logarithm gives the spin test, os/vector/patch.md,
line 56, and os/vector/bridge.md, lines 85–95. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch

open MeasureTheory PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Activation (Record pr continuous_pr)
open Amplitude (alignedExterior alignedUpdate inside)

variable {N : ℕ+} {i j : Fin N} {B D Λ : Finset Site}

theorem alignedMean_pos (hij : i ≠ j) (β : ℝ) (D : Finset Site) (U : Record i j)
    (F : C(↥D → Circle, ℝ)) (hp : ∀ z, 0 < F z) :
    0 < alignedMean β D (Amplitude.length U) F := by
  let w := fun z => weight β D (fun x => (alignedExterior hij U x).val)
    (Charge.joined (↥D) hij (inside D U, z))
  have hw : Continuous w := Amplitude.continuous_circleWeight hij β _ _
  have hpos (z : ↥D → Circle) : 0 < F z * w z := mul_pos (hp z) (Real.exp_pos _)
  rw [alignedMean_eq hij]
  apply div_pos _ (Amplitude.circleZ_pos _ _ _ _)
  change 0 < ∫ z, F z * w z ∂XY.product (↥D)
  rw [integral_pos_iff_support_of_nonneg (fun z => (hpos z).le)
    ((F.continuous.fun_mul hw).integrable_of_hasCompactSupport (.of_compactSpace _)),
    Set.eq_univ_of_forall (s := Function.support (fun z => F z * w z)) (fun z => (hpos z).ne'),
    measure_univ]
  exact zero_lt_one

theorem testBound_of_conditional (hij : i ≠ j) (β : ℝ)
    (μ : ProbabilityMeasure (SpinConfiguration N)) (g : B ⊆ D) (f : B ⊆ Λ)
    {R : Record i j → ℝ} (hR : Continuous R)
    (hu : ∀ U, ∀ H : C(↥B → Circle, ℝ),
      alignedMean β D (Amplitude.length U) (pull g H) -
        Real.log (alignedMean β Λ (Amplitude.length U)
          (pull f ⟨fun z => Real.exp (H z), H.continuous.rexp⟩)) ≤ R U) :
    TestBound B (alignedUpdate hij β D μ) (alignedUpdate hij β Λ μ)
      (∫ σ, R (pr i j σ) ∂μ.toMeasure) := by
  intro H hc hd
  let F : C(SpinConfiguration N, ℝ) := ⟨H,hc⟩
  let G : C(SpinConfiguration N, ℝ) := ⟨fun σ => Real.exp (H σ),hc.rexp⟩
  let a := fun σ => alignedMean β D (Amplitude.length (pr i j σ))
    (pull g (sampleTest hij B F (pr i j σ)))
  let b := fun σ => alignedMean β Λ (Amplitude.length (pr i j σ))
    (pull f (sampleTest hij B G (pr i j σ)))
  have ha : Continuous a := continuous_sample_mean hij β g F
  have hb : Continuous b := continuous_sample_mean hij β f G
  have hp (σ) : 0 < b σ :=
    alignedMean_pos hij β Λ (pr i j σ) _ (fun _ => Real.exp_pos _)
  have hj : (∫ σ, Real.log (b σ) ∂μ.toMeasure) ≤ Real.log (∫ σ, b σ ∂μ.toMeasure) := by
    simpa only [ContinuousMap.one_apply, ContinuousMap.coe_mk, Real.log_one, sub_zero, one_mul]
      using log_integral_ge μ.toMeasure 1 ⟨b,hb⟩ (fun _ => zero_lt_one) hp (by simp)
  change (∫ σ, F σ ∂(alignedUpdate hij β D μ).toMeasure) -
    Real.log (∫ σ, G σ ∂(alignedUpdate hij β Λ μ).toMeasure) ≤ _
  rw [← integral_sampleTest hij β μ g F hd,
    ← integral_sampleTest hij β μ f G (fun σ τ he => congrArg Real.exp (hd σ τ he))]
  refine (sub_le_sub_left hj _).trans ?_
  have ia := ha.integrable_of_hasCompactSupport (μ := μ.toMeasure) (.of_compactSpace _)
  have il := (hb.log (fun σ => (hp σ).ne')).integrable_of_hasCompactSupport
    (μ := μ.toMeasure) (.of_compactSpace _)
  change (∫ σ, a σ ∂μ.toMeasure) - (∫ σ, Real.log (b σ) ∂μ.toMeasure) ≤ _
  rw [← integral_sub ia il]
  exact integral_mono (ia.sub il)
    ((hR.comp (continuous_pr i j)).integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun σ => hu (pr i j σ) (sampleTest hij B F (pr i j σ)))

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch
end
