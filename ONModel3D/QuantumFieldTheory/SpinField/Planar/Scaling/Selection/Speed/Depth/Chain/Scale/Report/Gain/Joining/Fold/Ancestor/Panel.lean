module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Subword
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Forward

/-! Every small cylinder is a test of a single larger input and output experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

open Critical Reference Meet Meet.Reading
open Meet.Detection (signal)
open Meet.Posterior (Base)
open Meet.Resolvent (Sequence)

variable {A E X : Type} [Fintype A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S T : Finset Site} (B : Reading.Tests A E)
    (b : Base ℕ X (E →L[ℝ] ℝ)) (r : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × (E →L[ℝ] ℝ))))

open Meet.Taylor (table)

variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q z : Letters A} {U : Finset Site} {m : ℕ} {K : Channel m A}

variable {k N s : ℕ} {x : X} {i : ℤ} {D : Finset Site} {δ : ℝ}

theorem within_sheet (hq : ∀ S y, 0 < entries q S y) (hz : ∀ S y, 0 < entries z S y)
    (hv : K.support T ⊆ U) (ht : box N ⊆ T)
    (h : ∀ d ≤ k, ∀ f : (↥(box N) → A) → ℝ, (∀ y, |f y| ≤ 1) →
      let g := f ∘ Meet.Reading.project ht
      |coeff d (reading (table q hq U) (relative q (B.cylinders.words b r i) s x U)
          (blockMean (Meet.Taylor.kernel hv) g)) -
        coeff d (reading (table z hz T) (relative z (B.cylinders.words b r (i+1)) s x T)
          (fun y => C (g y)))| ≤ δ) :
    Word.Survey.Advances K (B.cylinders.words b r i) (B.cylinders.words b r (i+1))
      s x k N δ := by
  intro d hd S hs f hf
  rw [transfer_read B b r i s d x hv (Finset.Subset.trans hs ht) hq,
    subword B b r (i+1) s d x (Finset.Subset.trans hs ht) hz]
  exact h d hd (f ∘ Meet.Reading.project hs) fun y => hf (Meet.Reading.project hs y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
