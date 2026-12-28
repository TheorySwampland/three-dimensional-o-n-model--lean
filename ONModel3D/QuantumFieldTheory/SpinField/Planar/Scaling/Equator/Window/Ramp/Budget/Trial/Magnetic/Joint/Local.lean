module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Separated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Plain

/-! # Exact cancellation of exterior reports at a pinned wall -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

namespace Joint

open LayerBridge.Surface (InRegion)

namespace Separated

variable {ν : Channel.State} {U J T : Finset Site} {D E : Finset White.Tag}
    {A B : Finset Tag} (h : Separated T D E A B) (hν : InRegion betaChi U ν)
    (hJ : J ⊆ U) (ht : T ⊆ U \ J) (hn : neighborhood T \ T ⊆ J)
    (X : ℝ) (p : Sample)

include h hν hJ ht hn

theorem unnormalized {f : Channel.Field → ℝ} (hf : Continuous f)
    (hs : ∀ σ τ, (∀ x ∈ T, σ x = τ x) → f σ = f τ) :
    ratio ν X U J E B p * (∫ σ, f σ ∂(state ν X U J E B p).toMeasure) =
      ratio ν X U J D A p * (∫ σ, f σ ∂(state ν X U J D A p).toMeasure) *
        ratio ν X U J (E \ D) (B \ A) p := by
  have hi : Continuous fun σ => f σ * likelihood X D A σ (output p) :=
    hf.mul (continuous_likelihood ..)
  have he : ∀ σ τ, (∀ x ∈ T, σ x = τ x) →
      f σ * likelihood X D A σ (output p) = f τ * likelihood X D A τ (output p) :=
    fun σ τ hx => congrArg₂ (· * ·) (hs _ _ hx) (h.inside X _ σ τ hx)
  rw [ratio_average ν X U J E B p hf,ratio_average ν X U J D A p hf,
    ratio_eq ν X U J (E \ D) (B \ A) p,Substitute.plain_mean hν hJ ht hn X p hi he]
  refine Eq.trans ?_ (Substitute.plain_product hν hJ ht hn X p hi he
    (continuous_likelihood ..) (h.outside X (output p)))
  exact integral_congr_ae (.of_forall fun σ => by
    simp only [h.split X σ (output p),mul_assoc])

theorem ratio_eq_mul :
    ratio ν X U J E B p = ratio ν X U J D A p * ratio ν X U J (E \ D) (B \ A) p := by
  simpa only [integral_const,probReal_univ,one_smul,mul_one] using
    h.unnormalized hν hJ ht hn X p (continuous_const (y := (1:ℝ))) (by intros; rfl)

theorem mean {f : Channel.Field → ℝ} (hf : Continuous f)
    (hs : ∀ σ τ, (∀ x ∈ T, σ x = τ x) → f σ = f τ) :
    (∫ σ, f σ ∂(state ν X U J E B p).toMeasure) =
      ∫ σ, f σ ∂(state ν X U J D A p).toMeasure := by
  apply mul_left_cancel₀ (ratio_pos ν X U J E B p).ne'
  rw [h.unnormalized hν hJ ht hn X p hf hs,h.ratio_eq_mul hν hJ ht hn X p]
  ac_rfl

theorem prediction_eq {j : Tag} (hj : j.2.1 ⊆ T) (i : Fin 2) :
    prediction ν X U J E B p j i = prediction ν X U J D A p j i := by
  exact h.mean hν hJ ht hn X p (Signs.Tail.continuous_clipped j i)
    (fun σ τ he => congrArg (fun x => Relay.clipped x i)
      (Relay.reading_congr (σ := σ) (τ := τ) (fun x hx => he x (hj hx)) j.2.2))

end Separated

end Joint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
