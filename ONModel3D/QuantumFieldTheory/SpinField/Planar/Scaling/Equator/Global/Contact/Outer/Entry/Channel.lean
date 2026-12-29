module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Label.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Label.Ring
import Mathlib.Tactic.Positivity

/-! Finite channels from the two one-sided extensions and the
approximation of their conditional overlap entries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry

open MeasureTheory Matrix Channel
open Recovery.Block.Variation (cell)

def price (δ d ε : ℝ) := 2 * Real.sqrt δ + (2*ε + 2*d + 2 * Real.sqrt δ)

variable {Ω X Y U V Z I J : Type} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [Fintype U] [Fintype V] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSpace V] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] [MeasurableSingletonClass U] [MeasurableSingletonClass V]
    [DecidableEq I] [DecidableEq J] [DecidableEq U] [DecidableEq V]
    [Fintype I] [Fintype J] [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {μ : Measure Ω} [IsFiniteMeasure μ] {q : Ω → (X × U) × (Y × V)} {z : Ω → Z}
    {P : Matrix ((X × U) × (Y × V)) Z ℝ}
    (a : X × U → I) (b : Y × V → J)
    [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y] [Nonempty I] [Nonempty J]
    [Nonempty U] [Nonempty V] {K L : Type} [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L]

theorem channel (hq : Measurable q) (hz : Measurable z)
    (hP : ∀ x k, μ.real (cell q x ∩ cell z k) = P x k) (ht : ∑ k, ∑ x, P x k = 1)
    (c : U → K) (e : V → L) (G : K × L → Matrix (I × J) (I × J) ℝ)
    {δ d ε : ℝ} (hd : 0 ≤ d) (hε : 0 ≤ ε)
    (hf : Label.leftError a P + Label.rightError b P ≤ δ)
    (hc : Label.ringError c e (fun w => μ.real (cell (ring q) w)) ≤ d)
    (hg : (∑ i, ∑ j, ∫ x, |data (ring q) z μ (signal q a b i) (signal q a b j) x -
      G (Prod.map c e (ring q x)) i j| ∂μ) ≤ ε) :
    let ρ := P.map Real.sqrt * (P.map Real.sqrt)ᵀ
    Via (I × K) (J × L) (price δ d ε) (((discardRecord X U).tensor (discardRecord Y V)).map ρ) ρ := by
  have hp (x k) : 0 ≤ P x k := (hP x k) ▸ measureReal_nonneg
  obtain ⟨H,hH,hn,he⟩ := normalized_gram a b hq hz hP
  have hs := gram_error (measurable_ring hq) hz (mem_signal a b hq)
    (Label.table_nonneg _ _ hp) (signal_integral a b hq hP) he (fun w => G (Prod.map c e w))
  have ht' := Label.ring c e (fun _ => measureReal_nonneg) hH hn G hc (hs.trans hg)
  apply Label.channel a b hp ht hf (η := 2*ε + 2*d) (by positivity)
  rw [show labelGram (Label.labels a b P) = _ from funext he]
  exact ht'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry
end
