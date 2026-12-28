module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Charge.Short
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Chosen.Definition

/-! A finite-volume estimate for discarded marks, with separate
charges for short arms, concentration in a small cube, and returns.
The two inner offsets are kept independent. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Cover

open NonGaussian.Bridge (freeGraph ordinary)
open NonGaussian.Threshold (betaChi_pos)
open IntegerCharge.Growth.History (State)
open Scaling.Record.Contact (Annulus region clock unit returns)
open Saving (Cell)
open scoped ENNReal Classical

def ShortAt (ν : State) (V : Annulus) (N j d : ℕ) (C : ℝ) : Prop :=
  ∀ (E : Cell N → Cell N × Cell N → ℝ≥0∞) (τ : ℝ), 0 < τ →
    (∀ (z : Site) (U : Cell N × Cell N), (∑ x ∈ Finset.univ.filter
      (fun x : Cell N => x.val-z ∈ box (2^(j-d))), E x U) ≤
      ENNReal.ofReal (τ * clock ν j) * ∑' w : List (Cell N),
        if ∃ a ∈ w, a.val-z ∈ box (2^(j-d))
          then ordinary (freeGraph betaChi_pos.le (box N)) 1 U.1 U.2 w else 0) →
    (∑ x ∈ Finset.univ.filter (fun x : Cell N => x.val ∈ region V j),
      ENNReal.ofReal (unit ν j) * ∑ U ∈ Saving.ends V N j x.val, E x U) ≤
        ENNReal.ofReal (C * τ * clock ν j)

def PenaltyBound (ν : State) (V : Annulus) : Prop :=
  ∀ {N j d l : ℕ} {C τ S L : ℝ}, d ≤ l → l ≤ j → 0 < C → 0 < τ → 0 < L →
    L ≤ (2:ℝ)^(j-l) → 2 * (2:ℝ)^(j-d) < S → S ≤ (2:ℝ)^j → S ≤ V.a/2 * 2^j →
    ShortAt ν V N j d C →
    (∑ x ∈ Finset.univ.filter (fun x : Cell N => x.val ∈ region V j),
      Saving.Amplitude.penalty ν V N j S L ((2:ℝ)^(j-l)) (τ * clock ν j) x) ≤
      4 * (ENNReal.ofReal (8*C*τ * clock ν j) + Chosen.highMass ν V N j l τ +
        ENNReal.ofReal (returns ν V N j (2*2^(j-d)) S))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Cover
