module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Flow.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Rough.Moment
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Private.Estimate
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair
import Mathlib.Tactic.Ring

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Rough

open MeasureTheory Recovery.Layer.Match
open UniqueCFT.Report (Law)
open Gain.Private (differential differential_continuous differential_difference)
open OrderedPhase.Wick (abs_integral_mul_le_sqrt)

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

private theorem compact_integrable {g : Ω → ℝ} (hg : Continuous g) :
    Integrable g ν.toMeasure :=
  hg.integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem square_product {F G : Ω → ℝ} {B h : ℝ} (hB : 0 ≤ B) (hh : 0 ≤ h)
    (hu : Square ν F B) (hv : Square ν G (B*h^2)) :
    (∫ σ, F σ * G σ ∂ν.toMeasure) ≤ B*h := by
  calc
    _ ≤ |∫ σ, F σ * G σ ∂ν.toMeasure| := le_abs_self _
    _ ≤ _ := abs_integral_mul_le_sqrt hu.integrable hv.integrable
    _ ≤ Real.sqrt B * Real.sqrt (B*h^2) :=
      mul_le_mul (Real.sqrt_le_sqrt hu.bound) (Real.sqrt_le_sqrt hv.bound)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_mul hB, Real.sqrt_sq hh, ← mul_assoc, Real.mul_self_sqrt hB]

/-- The integrated table derivative is controlled by the first moment
of the signed difference and the product of the two square bounds. -/
theorem table {I A : Type} [Fintype I] [Fintype A] [DecidableEq I]
    (p q : Ω → I → Law A) (v w : Ω → I → A → ℝ) (f : (I → A) → ℝ)
    {B h : ℝ} (hB : 0 ≤ B) (hh : 0 ≤ h)
    (hp : ∀ i a, Continuous (fun σ => (p σ i).mass a))
    (hq : ∀ i a, Continuous (fun σ => (q σ i).mass a))
    (hv : ∀ i a, Continuous (fun σ => v σ i a))
    (hw : ∀ i a, Continuous (fun σ => w σ i a))
    (hvar : ∀ i, Square ν (fun σ => Draw.variation (p σ i) (q σ i)) (B*h^2))
    (hrow : ∀ i, Square ν (fun σ => ∑ a, |w σ i a|) B)
    (hdiff : ∀ i, (∫ σ, ∑ a, |v σ i a-w σ i a| ∂ν.toMeasure) ≤ B*h)
    (hf : ∀ y, |f y| ≤ 1) :
    |(∫ σ, differential (p σ) (v σ) f ∂ν.toMeasure) -
      (∫ σ, differential (q σ) (w σ) f ∂ν.toMeasure)| ≤
      ((Fintype.card I : ℝ) + (Fintype.card I : ℝ)^2)*B*h := by
  let E (i : I) (σ : Ω) := ∑ a, |v σ i a-w σ i a|
  let W (i : I) (σ : Ω) := ∑ a, |w σ i a|
  let V (i : I) (σ : Ω) := Draw.variation (p σ i) (q σ i)
  have he (i : I) : Continuous (E i) :=
    continuous_finsetSum _ fun a _ => ((hv i a).sub (hw i a)).abs
  have hprod (i j : I) : Continuous (fun σ => W i σ * V j σ) :=
    (hrow i).continuous.mul (hvar j).continuous
  have hprod_sum (i : I) : Continuous (fun σ => ∑ j, W i σ * V j σ) :=
    continuous_finsetSum _ fun j _ => hprod i j
  have hE : Integrable (fun σ => ∑ i, E i σ) ν.toMeasure :=
    compact_integrable (continuous_finsetSum _ fun i _ => he i)
  have hP : Integrable (fun σ => ∑ i, ∑ j, W i σ * V j σ) ν.toMeasure :=
    compact_integrable (continuous_finsetSum _ fun i _ => hprod_sum i)
  have hpoint (σ : Ω) : |differential (p σ) (v σ) f - differential (q σ) (w σ) f| ≤
      (∑ i, E i σ) + ∑ i, ∑ j, W i σ * V j σ := by
    simpa only [E, W, V, Finset.sum_mul_sum] using
      differential_difference (p σ) (q σ) (v σ) (w σ) f hf
  rw [← integral_sub (compact_integrable (differential_continuous p v f hp hv))
    (compact_integrable (differential_continuous q w f hq hw))]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ σ, (∑ i, E i σ) + ∑ i, ∑ j, W i σ * V j σ ∂ν.toMeasure :=
      integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (hE.add hP) (.of_forall hpoint)
    _ = (∑ i, ∫ σ, E i σ ∂ν.toMeasure) + ∑ i, ∑ j, ∫ σ, W i σ * V j σ ∂ν.toMeasure := by
      rw [integral_add hE hP,
        integral_finsetSum _ (fun i _ => compact_integrable (he i)),
        integral_finsetSum _ (fun i _ => compact_integrable (hprod_sum i))]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ =>
        integral_finsetSum _ fun j _ => compact_integrable (hprod i j))
    _ ≤ (∑ _ : I, B*h) + ∑ _ : I, ∑ _ : I, B*h :=
      add_le_add (Finset.sum_le_sum fun i _ => hdiff i)
        (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          square_product hB hh (hrow i) (hvar j))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Rough
end
