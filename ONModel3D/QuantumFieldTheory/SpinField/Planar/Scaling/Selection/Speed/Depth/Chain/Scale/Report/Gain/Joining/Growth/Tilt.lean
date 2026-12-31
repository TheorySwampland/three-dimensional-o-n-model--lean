module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Mixture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Display
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Tilt
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Tilt

/-! The unnormalized weight is evaluated before the private rows in the
interval. Both conditional expectations have the same normalizing factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth

open Finset
open Joining.Shield.Frontier (Ordered)
open UniqueCFT.Report (Law)
open scoped Classical

variable {I Ω T B : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] {K : Ordered I A Ω} {σ : Ω}

open MeasureTheory
open Joining.Shield.Frontier (Sample Display)
open Joining.Shield.Frontier.Letter (weight_mean)

variable [MeasurableSpace Ω] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {π : SpinConfiguration 2 → Ω}
    {μ : Measure (Ω × (∀ i, A i))} {p : (∀ i, A i) → ℝ} {l : ℕ} {C : ℝ} {w : Ω × (∀ i, A i) → ℝ}

theorem mixture_tilt (h : Sample ν π K μ) (hw : Measurable w)
    (hc : 0 < C) (hu : ∀ x, 0 < w x ∧ w x ≤ C)
    (he : ∀ σ x y, Earlier K l x y → w (σ,x) = w (σ,y))
    (hd : Display (μ.tilted (fun x => Real.log (w x))) Prod.snd p) :
    Mixture K l p := by
  intro f g hf hg heq
  rw [← hd.law f,← hd.law g,integral_tilted,integral_tilted]
  simp only [Real.exp_log (hu _).1,smul_eq_mul,div_mul_eq_mul_div,integral_div]
  rw [weight_mean h hw hc hu f hf,weight_mean h hw hc hu g hg]
  exact congrArg (· / ∫ x, w x ∂μ) (integral_congr_ae (.of_forall fun σ =>
    heq (π σ) (fun x => w (π σ,x)) (he (π σ))))

theorem mixture_free (h : Sample ν π K μ) (hd : Display μ Prod.snd p) :
    Mixture K l p := by
  intro f g hf hg heq
  have hb (u : (∀ i, A i) → ℝ) (hu : ∀ w, u w ∈ Set.Icc 0 1) :
      (∑ w, p w * u w) = ∫ σ, (K.law (π σ)).mean u ∂ν.toMeasure := by
    rw [← hd.law]
    exact h.mean _ ⟨(measurable_of_countable u).comp measurable_snd,
      fun x => (hu x.2).1,fun x => (hu x.2).2⟩
  rw [hb _ hf,hb _ hg]
  apply integral_congr_ae
  refine .of_forall fun σ => ?_
  simpa only [one_mul] using heq (π σ) (fun _ => 1) (fun _ _ _ => rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth
end
