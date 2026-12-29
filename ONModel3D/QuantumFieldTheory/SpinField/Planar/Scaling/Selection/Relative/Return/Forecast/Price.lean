module

import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Entropy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Forecast.Projection

/-! Conditional Pinsker with a test that can also read all the
original pinned spins. The additional data are the exact angles
at sites of the first white table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Forecast

open MeasureTheory StatisticalMechanics Finset UniqueCFT.Entropy
open NonGaussian (betaChi)
open Equator.Window
open Equator.Window.Ramp Equator.Window.Ramp.Budget.Trial
open Equator.Window.Ramp.Budget.Trial.Magnetic (Sample On)
open Equator.Window.Bridge.Relative (forecast measurable_forecast forecast_on)
open Equator.Window.Ramp.Shell.Fisher (replaceState measurable_replaceState sample_integral)
open Stress.Fixed.Construction.Posterior.Precision (abs_mean)
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)

variable {ν : Ramp.Channel.State} {X : ℝ} {U J P Q : Finset Site} {D : Finset White.Tag}
    {f g : Ramp.Channel.Field → ℝ} {m : Sample → ℝ}

local notation "μ" => Magnetic.law ν X ∅
local notation "readout" => forecast ν X U J D ∅

open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Stress.Fixed.Gap.Report (Test)
open Equator.Window.Ramp.Shell.Fisher (priceOf priceOf_eq priceOf_nonneg cmi_price)
open scoped ENNReal

private theorem test_read (ν : Ramp.Channel.State) (X : ℝ) (U J Q : Finset Site)
    (D : Finset White.Tag) (p : Sample) (hf : Measurable f)
    (hl : DependsOn f ((J ∪ Q : Finset Site) : Set Site)) :
    forecast ν X U J D ∅ f p = ∫ e, f (fillRegion Q p.1.1 e)
      ∂Magnetic.reading ν X U J D ∅ p Q := by
  let a := fun e => f (fillRegion Q p.1.1 e)
  have hm : Measurable a := hf.comp (continuous_fill Q p.1.1).measurable
  change _ = ∫ e, a e ∂_
  rw [Magnetic.reading,integral_map (continuous_read Q).measurable.aemeasurable
    hm.aestronglyMeasurable]
  unfold forecast
  erw [Magnetic.integral_state _ _ _ _ _ _ _ hf,
    Magnetic.integral_state _ _ _ _ _ _ _ (hm.comp (continuous_read Q).measurable)]
  refine integral_congr_ae (.of_forall fun e => ?_)
  dsimp only [Function.comp_apply,a]
  refine congrArg (_ * ·) (hl ?_)
  intro x hx
  by_cases h : x ∈ Q
  · simp [fillRegion,LayerBridge.Exterior.read,h]
  have hj : x ∈ J := (mem_union.mp hx).resolve_right h
  simp [fillRegion,h,hj]

theorem cost (ν : Ramp.Channel.State) (X : ℝ) (D : Finset White.Tag)
    (hQ : Q ⊆ U \ (J ∪ P)) (hf : Measurable f) (hb : ∀ σ, |f σ| ≤ 1)
    (hl : DependsOn f ((J ∪ Q : Finset Site) : Set Site)) (p : Sample) :
    (forecast ν X U (J ∪ P) D ∅ f p - forecast ν X U J D ∅ f p)^2 ≤
      2 * priceOf ν X U J P Q D ∅ p := by
  have he := priceOf_eq ν X D ∅ p hQ
  have hk := Stress.Fixed.Construction.Posterior.pinsker (he ▸ ENNReal.ofReal_ne_top :
    InformationTheory.klDiv (Magnetic.reading ν X U (J ∪ P) D ∅ p Q)
      (Magnetic.reading ν X U J D ∅ p Q) ≠ ⊤)
  rw [he,ENNReal.toReal_ofReal (priceOf_nonneg ν X D ∅ p hQ)] at hk
  have ht : Test (fun e => f (fillRegion Q p.1.1 e)) 1 :=
    ⟨hf.comp (continuous_fill Q p.1.1).measurable, fun _ => hb _⟩
  have hi : DependsOn f ((J ∪ P ∪ Q : Finset Site) : Set Site) :=
    hl.mono (Finset.coe_subset.mpr (union_subset_union subset_union_left (Subset.refl _)))
  rw [test_read ν X U _ Q D p hf hi,test_read ν X U _ Q D p hf hl,← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (ht.variation.trans_eq (one_mul _)) 2).trans hk

theorem paid (hν : ResamplesWindow betaChi U ν) (hj : J ⊆ U)
    (hp : P ⊆ U) (hq : Q ⊆ U \ (J ∪ P)) (hd : ∀ i ∈ D, i.1 ∈ U)
    (hf : Measurable f) (hb : ∀ σ, |f σ| ≤ 1)
    (hl : DependsOn f ((J ∪ Q : Finset Site) : Set Site)) :
    (∫ p, (forecast ν X U (J ∪ P) D ∅ f p - readout f p)^2 ∂μ) ≤
      2 * cmi (White.H ν X) (truth P) (White.labels J D) (truth Q) := by
  obtain ⟨hi,he⟩ := cmi_price X hν hj hp hq hd
    (by simp : ∀ j ∈ (∅ : Finset Magnetic.Tag), j.2.1 ⊆ U)
  simp only [Magnetic.labels,Magnetic.fresh,image_empty,union_empty,Magnetic.cmi_old] at he
  have h := (bounded ν X U (J ∪ P) D hf hb).sub (bounded ν X U J D hf hb)
  rw [← he,← integral_const_mul]
  exact integral_mono ((h.pow 2).integrable _) (hi.const_mul 2) (cost ν X D hq hf hb hl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Forecast
end
