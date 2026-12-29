module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Pairing.Base.Conjugate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Pairing.Fee
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Pairing

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Slot (charge)

open scoped ComplexConjugate

variable {S : Finset Sweep.Site → ℝ} {A B C A' B' C' : Set ℂ}

theorem flip_motion :
    ∃ (v : ℂ) (a : Circle), ∀ z, -conj z = v + rotation a (conj z) :=
  ⟨0,-1,fun _ => by simp [rotation_apply]⟩

theorem flip_charge (hφ : Inner.FlipInvariant S) (ht : TranslationInvariant S)
    (ha : Sweep.Window A) (hb : Sweep.Window B) (hc : Sweep.Window C)
    (ha' : Sweep.Window A') (hb' : Sweep.Window B') (hc' : Sweep.Window C')
    (ea : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ A ↔ -conj z ∈ A')
    (eb : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ B ↔ -conj z ∈ B')
    (ec : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ C ↔ -conj z ∈ C') :
    charge S A B C = charge S A' B' C' :=
  motion_charge hφ ht (q := fun z => -conj z) flip_motion ha hb hc ha' hb' hc' ea eb ec

theorem south_swap (hφ : Inner.FlipInvariant S) (ht : TranslationInvariant S)
    (R e l r H : ℝ) : south S R e l r H = south S R e r l H := by
  have h₁ : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ lower l r H ↔ -conj z ∈ lower r l H := by
    filter_upwards with z
    simp only [lower,mem_ofPred_eq,Complex.neg_re,Complex.neg_im,Complex.conj_re,
      Complex.conj_im,neg_neg]
    grind
  have h₂ : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ bar R e ↔ -conj z ∈ bar R e := by
    filter_upwards with z
    simp [bar]
  have h₃ : ∀ᵐ z ∂(volume : Measure ℂ),
      z ∈ bar R e ∪ lower l r H ↔ -conj z ∈ bar R e ∪ lower r l H :=
    (h₂.and h₁).mono fun _ h => or_congr h.1 h.2
  have h {A B : Set ℂ} := motion_average (A := A) (B := B) hφ ht (q := fun z => -conj z) flip_motion
  rw [south,south,h (window_lower ..) (window_lower ..) h₁,
    h ((window_bar ..).union (window_lower ..)) ((window_bar ..).union (window_lower ..)) h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Pairing
end
