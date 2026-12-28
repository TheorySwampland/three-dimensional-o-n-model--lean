module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Stay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Reverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Charge.Screen

/-! Reverse saving along the contact sequence. First fix the
intermediate exit scale. The rejected marks determine the time
threshold and the separation radius. Only then is the innermost
radius chosen using the forward and reverse window estimates. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture

open NonGaussian Scaling.Record
open Scaling.Record.Axis (volumeWeight)
open IntegerCharge.Growth.History (State)

variable {ν : State} {B : ℕ} {p A K : ℝ}

theorem saving (hν : IsFreeBoundaryState betaChi ν)
    (hp : 3/2 < p) (hA : 0 < A) (hg : ∀ R, Charge.Regular (boxSum ν) p A R)
    (hB : 10 ≤ B) (hK : 0 < K) (hh : Contact.TimeBound ν B K)
    (hw : ∃ C > (0:ℝ), ∀ i j : ℕ, i ≤ j → volumeWeight ν i ≤ C * volumeWeight ν j)
    (V : Contact.Annulus) (hm : 20 ≤ V.a * 2^V.L)
    (u : ℕ → ℕ) (M : ℝ) (hM : 0 < M) (hf : Contact.Flat ν u M)
    (hc : Contact.Concentrated ν u) (hl : Contact.Late ν V u) :
    Contact.Saving ν V u := by
  have hu := hc.increasing.tendsto_atTop
  exact Saving.Amplitude.saving hν hp hA hg V hm u hu
    (Cover.penalty hν hp hA hg hB hK hh V u hu hl (Saving.Stay.bound hν V))
    (Saving.Forward.estimate hν hp hA hg hB hK hh hw V hm u M hM hf hu)
    (Saving.Reverse.estimate hν hp hA hg hw V hm u hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture
