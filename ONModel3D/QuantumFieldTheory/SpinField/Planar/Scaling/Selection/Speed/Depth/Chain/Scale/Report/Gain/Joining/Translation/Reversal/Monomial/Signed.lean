module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial.Masked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Signed

/-! Record the actual signed masses on the unassigned coordinates. The total variation is charged before evaluating any individual pin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial

open Finset MeasureTheory Reference Critical Network Network.Flow
open UniqueCFT.Report (Law splice)
open Shield.Frontier.Letter (Base)
open Shield.Frontier.Letter.Activation (Label)
open Shield.Frontier.Letter.Pairing (Two complexity)
open Shield.Zoom (signedMass bareCost bare_low bare_high)
open Acceleration.Support (Fiber)
open Scaling.Selection.Letter.Period.Magnetic.Placement (empty)
open scoped Classical
variable {A : Type} [Fintype A] {M : Finset Site}
    {P : Reference.Sensor (Field 2) A} {μ : FieldLaw 2}
    {κ : Type} {F : Frame κ} {η θ : Wide} {u r c : ℝ} {X : Finset Site}

abbrev Responses (F : Frame κ) (u r : ℝ) (X M : Finset Site) (A : Type) :=
  ∀ J : Finset ↥M, Fiber F u r X → (↥(unassigned M J) → A) → ℝ

structure SignedPins (P : Reference.Sensor (Field 2) A) (μ : FieldLaw 2) (c : ℝ)
    (H : Responses F u r X M A) : Prop where
  measured : ∀ J x, Measurable fun w => H J w x
  high : ∀ J w, ∑ x, |H J w x| ≤ bareCost F w.val
  low : ∀ J w, ∃ v, Measurable v ∧ (∀ ω, |v ω| ≤ Real.exp (c * complexity w.val)) ∧
    ∀ x, H J w x = signedMass P μ (unassigned M J) v x
  origin : ∀ w : Fiber F u r X, w.val = empty → ∀ x,
    H ∅ w x = signedMass P μ (unassigned M ∅) 1 x

def stamped (p : ↥M → A) (H : Responses F u r X M A) (w : Label.State (↥M) A F u r X) :=
  if ∀ i ∈ w.1.seen, w.1.value i = p i then H w.1.seen w.2 (p ∘ place M w.1.seen)
  else 0

variable {H : Responses F u r X M A} (h : SignedPins P μ c H)
include h

theorem SignedPins.measurable (p : ↥M → A) : Measurable (stamped p H) := by
  refine measurable_from_prod_countable_right fun a => ?_
  change Measurable (fun w => if ∀ i ∈ a.seen, a.value i = p i then
    H a.seen w (p ∘ place M a.seen) else 0)
  by_cases ha : ∀ i ∈ a.seen, a.value i = p i
  · simpa only [ite_eq_left ha] using h.measured a.seen (p ∘ place M a.seen)
  simp only [ite_eq_right ha]
  exact measurable_const

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial
end
