module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Child.Input
import Mathlib.Tactic.Ring

/-! Charge a joint test on the chosen words without paying for the number of possible words. The exterior remains at the original real tilt. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch.Child

open Finset
open Translation (Tilt)
open Recovery.Letter (Word)
open Precision.Chart (exposed)
open Shield.Frontier.Letter.Activation.Record (forgetWord)
open scoped Classical

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {m : ℕ} {S Y : Finset Site}
    (T : Tilt (Word A m)) (t : ℝ) (f : (↥S → Word A m) → ℝ)

def cavity (Y : Finset Site) :=
  ∑ p : ↥S → Word A m, f p * marked T t p Y

omit [MeasurableSingletonClass A] in
theorem cavity_eq (Y : Finset Site) :
    cavity T t f Y =
      Mask.read (Mask.factor T t T.zone)
        (fun x => exposed T t T.zone x * f (forgetWord T S x)) (Mask.visible T.zone Y) := by
  simp only [cavity,marked,Mask.read,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single_of_mem (forgetWord T S x) (mem_univ _)]
  · rw [symbol,ite_eq_left rfl]
    ring
  exact fun p _ hp => by simp [symbol,Ne.symm hp]

variable {T t} {δ K B : ℝ}

theorem cavity_bound (h : T.Disk δ K) (ht : |t| < δ)
    (hB : 0 ≤ B) (hf : ∀ x, |f x| ≤ B) (Y : Finset Site) :
    |cavity T t f Y / (T.partition t).re| ≤ B * 2^(T.zone \ Y).card := by
  have he : Mask.visible T.zone Y = (Mask.visible T.zone (T.zone \ Y))ᶜ := by
    ext i
    simp [Mask.mem_visible,i.property]
  rw [cavity_eq,he,← Mask.visible_card (show T.zone \ Y ⊆ T.zone from sdiff_subset)]
  exact Mask.local_read h ht _ hB fun x => hf (forgetWord T S x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch.Child
end
