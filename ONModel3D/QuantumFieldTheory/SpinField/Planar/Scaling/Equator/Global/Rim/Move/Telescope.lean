module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Axis
import Mathlib.Tactic.Linarith

/-! One side of the expansion. Removing the observed set from every buffer
allows either orientation of the same test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Move

open MeasureTheory Set Filter
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump
open Arm.Slot (charge charge_eq)

variable {S : Finset Sweep.Site → ℝ} {E C D T : Set ℂ}

def gain (S : Finset Sweep.Site → ℝ) (E C : Set ℂ) :=
  average S (E ∪ C) - average S (C \ E)

def debit (S : Finset Sweep.Site → ℝ) (E C T : Set ℂ) :=
  charge S E (C \ E) T

theorem gain_eq (S : Finset Sweep.Site → ℝ) (E C : Set ℂ) :
    gain S E C = average S (E ∪ (C \ E)) - average S (C \ E) := by
  rw [gain,show E ∪ (C \ E) = E ∪ C by grind]

theorem gain_anti (hs : Submodular S) (he : Sweep.Window E)
    (hc : Sweep.Window C) (hd : Sweep.Window D) (h : C ⊆ D) :
    gain S E D ≤ gain S E C := by
  rw [gain_eq,gain_eq]
  exact Buffer.forward hs he (hc.sdiff he) (hd.sdiff he) (fun _ hz => ⟨h hz.1,hz.2⟩)
    (disjoint_left.mpr fun _ hz hw => hw.2 hz)

theorem gain_sub (S : Finset Sweep.Site → ℝ) (he : Sweep.Window E)
    (hc : Sweep.Window C) (ht : Sweep.Window T) (hd : Disjoint E T) :
    gain S E C - gain S E (C ∪ T) = debit S E C T := by
  rw [debit,charge_eq S he (hc.sdiff he) ht,gain,gain,
    show E ∪ (C \ E) = E ∪ C by grind,
    show (C ∪ T) \ E = C \ E ∪ T by grind,union_assoc]
  ring

theorem gain_congr (ht : TranslationInvariant S) {p : ℂ → ℂ} (hp : Front.Rigid p)
    {E' C' : Set ℂ} (he : Sweep.Window E) (hc : Sweep.Window C)
    (he' : Sweep.Window E') (hc' : Sweep.Window C')
    (h : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ E ↔ p z ∈ E')
    (k : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ C ↔ p z ∈ C') :
    gain S E C = gain S E' C' := by
  unfold gain
  rw [hp.average ht (he'.union hc') (he.union hc)
    (show ∀ᵐ z ∂(volume : Measure ℂ), z ∈ E ∪ C ↔ p z ∈ E' ∪ C' from
      (h.and k).mono fun _ hz => or_congr hz.1 hz.2),
    hp.average ht (hc'.sdiff he') (hc.sdiff he)
    ((k.and h).mono fun _ hz => and_congr hz.1 (not_congr hz.2))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Move
end
