module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Posterior.Local
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Project each actual spin Gibbs kernel to the finite tape, and
identify it with the conditional kernel used in the raw sweep. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Posterior

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory

open StatisticalMechanics NonGaussian Carrier
open LayerBridge.Exterior (read continuous_read)
open Stress.Fixed.Construction.Mesh.Root
open Block (index region tile collar)
open Recovery.Letter (Word Sensor)
open Shield.Raw (Evidence Weight)
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {Λ T : Finset Site} {R L : ℕ} {P : Sensor A 0 L}

variable {μ : Measure (Word A R × Ω)} [IsProbabilityMeasure μ]
    {w : Weight Λ (Word A R)}

local notation "Check" => Stress.Fixed.Gap.Report.Test

theorem invariant (hc : Covers L Λ T) (ht : T ⊆ box R) (hs : Stationary P μ) :
    update P R Λ T ∘ₘ μ.map (record Λ) = μ.map (record Λ) := by
  let K := update P R Λ T
  let ρ := μ.map (record Λ)
  refine Measure.ext fun S hS => (measureReal_eq_measureReal_iff).mp ?_
  let f := S.indicator (fun _ => (1:ℝ))
  have hf : Check f 1 := ⟨measurable_const.indicator hS,fun x => by
    by_cases h : x ∈ S <;> simp [f,h]⟩
  have he : (∫ z, f z ∂K ∘ₘ ρ) = ∫ x, ∫ z, f z ∂K x ∂ρ :=
    Kernel.integral_comp (a := ()) (κ := Kernel.const Unit ρ) (η := K) (hf.integrable _)
  rw [← integral_indicator_one hS,← integral_indicator_one hS]
  refine he.trans ?_
  have hm : Measurable (fun x => ∫ z, f z ∂K x) :=
    (hf.1.stronglyMeasurable.integral_kernel (κ := K)).measurable
  change _ = ∫ x, f x ∂ρ
  unfold ρ
  rw [integral_map (record_measurable Λ).aemeasurable hm.aestronglyMeasurable,
    integral_map (record_measurable Λ).aemeasurable hf.1.aestronglyMeasurable]
  refine Eq.trans ?_ (hs T ht (hf.comp (record_measurable Λ)))
  refine integral_congr_ae (.of_forall fun q => ?_)
  change (∫ z, f z ∂update P R Λ T (record Λ q)) = _
  rw [update_eq hc,row]
  exact integral_map ((record_measurable Λ).comp
    (measurable_prodMk_left (x := q.1))).aemeasurable hf.1.aestronglyMeasurable

theorem identification [MeasurableSpace.CountableOrCountablyGenerated (Tape A R Λ) (Tape A R Λ)]
    (hc : Covers L Λ T) (ht : T ⊆ box R) (hs : Stationary P μ)
    (hw : μ.map (record Λ) = w.law) :
    ∀ᵐ q ∂μ, row P Λ T q = w.posterior (evidence A R L Λ T) (record Λ q) := by
  have : IsProbabilityMeasure w.law := hw ▸ inferInstanceAs (IsProbabilityMeasure (μ.map (record Λ)))
  let D := evidence A R L Λ T
  have hi := invariant hc ht hs
  rw [hw] at hi
  have he : update P R Λ T =ᵐ[w.law] w.posterior D := by
    refine unique hi (w.stationary D) ?_ ?_
    · exact fun x => (fixed x).mono fun _ hy =>
        ⟨(update_same hc hy).symm,(w.same D hy).symm⟩
    · exact fun x => (w.stay D x).mono fun _ hy =>
        ⟨(update_same hc hy).symm,(w.same D hy).symm⟩
  rw [← hw] at he
  filter_upwards [ae_of_ae_map (record_measurable Λ).aemeasurable he] with q hq
  exact (update_eq hc q).symm.trans hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Posterior
end
