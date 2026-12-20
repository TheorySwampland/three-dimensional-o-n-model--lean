module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.DoubleFlip
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Field
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Moment
import Mathlib.Tactic.Positivity

/-! The two sign averages in longitudinal-zero/short.md, line 15.
Site-dependent signs preserve the product reference measure and the
field factor. The interaction weight stays inside their sum.
A spatially constant pair of signs also preserves the interaction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open MeasureTheory StatisticalMechanics.PhaseDiagram
open Critical.Activation

variable {N : ℕ+} {i j e : Fin N} {T : Type} [Fintype T]

theorem total_flipSites (hei : e ≠ i) (hej : e ≠ j) (ξ ζ : T → Bool) (η : T → Spin N) :
    total e (flipSites i j ξ ζ η) = total e η := by
  simp only [total, flipSites, doubleFlip_other hei hej]

variable [AddCommGroup T] {F : (T → Spin N) → ℝ}

theorem integral_fieldLaw_nonneg_of_flips [DecidableEq T] (β : ℝ) (π : Site →+ T) (H : ℝ)
    (hei : e ≠ i) (hej : e ≠ j) (hF : Continuous F)
    (hsum : ∀ η, 0 ≤ ∑ ξ : T → Bool, ∑ ζ : T → Bool,
      F (flipSites i j ξ ζ η) * torusWeight β π (flipSites i j ξ ζ η)) :
    0 ≤ ∫ η, F η ∂(fieldLaw β π e H).toMeasure := by
  let A (η : T → Spin N) := F η * Real.exp (H * total e η) * torusWeight β π η
  have hc : Continuous A :=
    (hF.mul ((continuous_total e T).const_mul H).rexp).mul (continuous_torusWeight N β π)
  have hi (ξ ζ : T → Bool) : Integrable (fun η => A (flipSites i j ξ ζ η)) (spinProduct N T) :=
    (hc.comp (continuous_flipSites i j ξ ζ)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (ξ ζ : T → Bool) :
      (∫ η, A (flipSites i j ξ ζ η) ∂spinProduct N T) = ∫ η, A η ∂spinProduct N T :=
    (flipSites_preserving i j ξ ζ).integral_comp (flipSites_measurableEmbedding i j ξ ζ) A
  have hp : 0 ≤ ∫ η, ∑ ξ : T → Bool, ∑ ζ : T → Bool, A (flipSites i j ξ ζ η)
      ∂spinProduct N T := by
    apply integral_nonneg
    intro η
    have h := mul_nonneg (hsum η) (Real.exp_pos (H * total e η)).le
    simp only [Finset.sum_mul] at h
    simp only [A, total_flipSites hei hej, mul_right_comm _ (Real.exp (H * total e η))]
    exact h
  have hζ (ξ : T → Bool) :
      (∫ η, ∑ ζ : T → Bool, A (flipSites i j ξ ζ η) ∂spinProduct N T) =
        ∑ ζ : T → Bool, ∫ η, A (flipSites i j ξ ζ η) ∂spinProduct N T :=
    integral_finsetSum _ fun ζ _ => hi ξ ζ
  rw [integral_finsetSum _ (fun ξ _ => integrable_finsetSum _ fun ζ _ => hi ξ ζ)] at hp
  simp only [hζ, he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hp
  have hcard : 0 < (Fintype.card (T → Bool) : ℝ) := by positivity
  rw [integral_fieldLaw, integral_torusLaw]
  exact div_nonneg (div_nonneg (nonneg_of_mul_nonneg_right
    (nonneg_of_mul_nonneg_right hp hcard) hcard) (torusPartition_pos N β π).le)
      (fieldFactor_pos β π e H).le

theorem integral_fieldLaw_const_flip (β : ℝ) (π : Site →+ T) (H : ℝ)
    (hei : e ≠ i) (hej : e ≠ j) (u v : Bool) (F : (T → Spin N) → ℝ) :
    (∫ η, F (flipSites i j (fun _ => u) (fun _ => v) η) ∂(fieldLaw β π e H).toMeasure) =
      ∫ η, F η ∂(fieldLaw β π e H).toMeasure := by
  have h := Critical.Charge.integral_torusLaw_rotate β π (doubleFlipIsometry i j u v)
    (fun η => F η * Real.exp (H * total e η))
  let φ := flipSites i j (fun _ : T => u) (fun _ => v)
  change (∫ η, F (φ η) * Real.exp (H * total e (φ η)) ∂(torusLaw N β π).toMeasure) = _ at h
  simp only [φ, total_flipSites hei hej] at h
  rw [integral_fieldLaw, integral_fieldLaw, h]

theorem integral_fieldLaw_zero_of_flip (β : ℝ) (π : Site →+ T) (H : ℝ)
    (hei : e ≠ i) (hej : e ≠ j) (u v : Bool)
    (hflip : ∀ η, F (flipSites i j (fun _ => u) (fun _ => v) η) = -F η) :
    (∫ η, F η ∂(fieldLaw β π e H).toMeasure) = 0 := by
  have h := integral_fieldLaw_const_flip β π H hei hej u v F
  simp only [hflip, integral_neg] at h
  exact eq_zero_of_neg_eq h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
