module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Weighted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Loss.Damage
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Marked.Law

/-! Apply the two-label loss estimate only at retained endpoints.
The loss is measured at the end of the entire ordinary bridge. The
integral is unnormalized, even when a bridge has zero mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump

open MeasureTheory NonGaussian.Bridge
open Scaling.Thermal.Length
open Scaling.Thermal.Length.Arrival (four four_nonneg)
open Scaling.Thermal.Length.Weak.Loss (damage damage_nonneg)

variable {I E α : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : Graph I E) (q : I → ℝ) (T : Finset α) (P : α → I)
    {D U H : ℝ} {y v : I}

def loss (y v : I) : ℝ :=
  ∫ t, damage G q T P (t 0) ∂Marked.law G q y v

theorem loss_nonneg (hq : 0 ≤ q) (y v : I) : 0 ≤ loss G q T P y v :=
  integral_nonneg_of_ae ((Marked.law_bound G y v hq).mono fun _ h => damage_nonneg _ _ _ _ h.2)

structure Retained (D H : ℝ) (y v : I) : Prop where
  positive : 0 < ∑ i ∈ T, response G q v (P i)
  upper : ∀ i ∈ T, T.card * response G q v (P i) ≤ D * ∑ j ∈ T, response G q v (P j)
  estimate : (∑ i ∈ T, ∑ j ∈ T, four G y v (P i) (P j) q) ≤ H * loss G q T P y v

theorem Retained.gain (hT : T.Nonempty) (hD : 0 ≤ D) (hU : 0 ≤ U)
    (hu : ∀ i ∈ T, ∑ j ∈ T, response G q (P i) (P j) ≤ U * T.card)
    (h : Retained G q T P D H y v) :
    (∑ i ∈ T, response G q y (P i) * response G q (P i) v)^2 ≤
      response G q y v * (2 * D * U * (H * loss G q T P y v)) :=
  (gram_window G q y v T P).trans
    (mul_le_mul_of_nonneg_left
      ((weighted G q y v T P hT hD hu h.positive h.upper).trans
        (mul_le_mul_of_nonneg_left h.estimate (by positivity))) (response_nonneg ..))


variable {β : Type} {F F' : Finset β} (Q : β → I)

theorem gain (hq : 0 ≤ q) (hT : T.Nonempty) (hD : 0 ≤ D) (hU : 0 ≤ U) (hH : 0 ≤ H)
    (hu : ∀ i ∈ T, ∑ j ∈ T, response G q (P i) (P j) ≤ U * T.card)
    (hf : F' ⊆ F) (h : ∀ v ∈ F', Retained G q T P D H y (Q v)) :
    (∑ v ∈ F', ∑ i ∈ T, response G q y (P i) * response G q (P i) (Q v))^2 ≤
      (∑ v ∈ F, response G q y (Q v)) *
        (2 * D * U * (H * ∑ v ∈ F, loss G q T P y (Q v))) := by
  let b v := 2 * D * U * (H * loss G q T P y (Q v))
  have hb (v) : 0 ≤ b v := mul_nonneg (by positivity)
    (mul_nonneg hH (loss_nonneg G q T P hq _ _))
  rw [Finset.mul_sum _ _ H, Finset.mul_sum _ _ (2 * D * U)]
  refine le_trans ?_ (mul_le_mul
    (Finset.sum_le_sum_of_subset_of_nonneg hf (f := fun v => response G q y (Q v))
      (fun _ _ _ => response_nonneg ..))
    (Finset.sum_le_sum_of_subset_of_nonneg hf (f := b) (fun _ _ _ => hb _))
    (Finset.sum_nonneg fun _ _ => hb _) (Finset.sum_nonneg fun _ _ => response_nonneg ..))
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul F' (fun _ _ => response_nonneg ..)
    (fun _ _ => hb _) (fun v hv => Retained.gain G q T P hT hD hU hu (h v hv))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump
end
