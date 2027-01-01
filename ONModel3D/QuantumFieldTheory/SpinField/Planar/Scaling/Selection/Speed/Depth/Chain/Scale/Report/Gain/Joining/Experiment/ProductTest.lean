module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Weighted

/-! Take the limit of a finite product of unnormalized prices and one additional observation. The cardinality is fixed before this limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter MeasureTheory Reference
open UniqueCFT.Report (Law)
open Recovery.Separation.Transfer (Vanishes)
open scoped Classical Topology

namespace Reading

local notation "Check" => Stress.Fixed.Gap.Report.Test

variable {X : Type} [MeasurableSpace X] {I B : Type} [Fintype I] [Fintype B]
    {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : ProbabilityMeasure Y} {ν : ProbabilityMeasure Z}
    {ρ : ProbabilityMeasure X} {π : ℕ → X → Y} {G : X → Z}

theorem weighted_product {f : I → ℕ → Y → Law B} {g : I → Z → Law B}
    {u : ℕ → Y → ℝ} {v : Z → ℝ} {w : I → B → ℝ}
    (hπ : ∀ n, MeasurePreserving (π n) ρ.toMeasure μ.toMeasure)
    (hG : MeasurePreserving G ρ.toMeasure ν.toMeasure)
    (hu : ∀ n, Check (u n) 1) (hv : Check v 1)
    (he : Vanishes ρ.toMeasure (fun n x => u n (π n x) - v (G x)))
    (hf : ∀ i n b, Measurable fun y => (f i n y).mass b)
    (hg : ∀ i b, Measurable fun z => (g i z).mass b)
    (hw : ∀ i b, w i b ∈ Set.Icc (0:ℝ) 2)
    (hc : ∀ i b, Vanishes ρ.toMeasure (fun n x =>
      (f i n (π n x)).mass b - (g i (G x)).mass b)) (p : ℝ) :
    Tendsto (fun n => ∫ y, u n y * ((∏ i, (f i n y).mean (w i))/p) ∂μ.toMeasure) atTop
      (𝓝 (∫ z, v z * ((∏ i, (g i z).mean (w i))/p) ∂ν.toMeasure)) := by
  have h := retained_product
    (f := fun i n y => (f i n y).mean (w i)/2)
    (g := fun i z => (g i z).mean (w i)/2) hπ hG hu hv he
    (fun i n => price_test (hf i n) (hw i)) (fun i => price_test (hg i) (hw i))
    (fun i => price_error (P := fun n x => f i n (π n x))
      (R := fun _ x => g i (G x)) (hc i) (w i))
  simp only [prod_div_distrib,prod_const,card_univ,← mul_div_assoc,integral_div] at h ⊢
  simpa only [div_mul_cancel₀ _ (show (2:ℝ)^Fintype.card I ≠ 0 by positivity)] using
    (h.mul_const ((2:ℝ)^Fintype.card I)).div_const p

end Reading
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
