module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Step
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Forward comparison on the original pair of moving Taylor expansions at adjacent integer offsets. -/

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

open Chain.Scale.Report.Gain.Carrier.Balance (attach)
variable {W : (↥U → A) → Direction} {V : (↥T → A) → Direction}
    {L : ((↥U → A) × (↥T → A)) → Direction} {a₀ a₁ a₂ H M P I J : ℝ}

set_option maxHeartbeats 850000 in
theorem advances (hq : ∀ S y, 0 < entries q S y) (hz : ∀ S y, 0 < entries z S y)
    (he : K.push q = z) (hv : K.support T ⊆ U) (ht : box N ⊆ T)
    (hd : D ⊆ T) (hs : Disjoint (box N) D)
    (hw : ∀ y, constantCoeff (W y) = 1) (hV : ∀ y, constantCoeff (V y) = 1)
    (hl : ∀ y w : ((↥U → A) × (↥T → A)),
      Meet.Reading.project hd y.2 = Meet.Reading.project hd w.2 → L y = L w)
    (hD : Residual (attach (table q hq U) (Meet.Taylor.kernel hv))
      Prod.snd (Meet.Reading.project hd ∘ Prod.snd)
      (W ∘ Prod.fst) (V ∘ Prod.snd) L k 2 J M I P)
    (hT : BoundedJet (table z hz T) k 2 H (relative z (B.cylinders.words b r (i+1)) s x T))
    (hc : ∀ d ≤ k, ∀ f : (↥(box N) → A) → ℝ, (∀ y, |f y| ≤ 1) →
      let g := f ∘ Meet.Reading.project ht
      let G := blockMean (Meet.Taylor.kernel hv) g
      let R := reverseStep (table q hq U) (Meet.Taylor.kernel hv) W G
      let t := relative z (B.cylinders.words b r (i+1)) s x T
      let u := relative q (B.cylinders.words b r i) s x U
      let projectTest := centeredTest (table z hz T) (Meet.Reading.project hd) V
      |coeff d (reading (table z hz T) t (projectTest fun y => C (g y)))| ≤ a₀ ∧
      |coeff d (reading (table z hz T) t (projectTest R))| ≤ a₁ ∧
      |coeff d (reading (table q hq U) u G) - coeff d (reading (table z hz T) t R)| ≤ a₂)
    (hp : forwardPrice a₀ a₁ a₂ H M I P J ≤ δ) :
    Word.Survey.Advances K (B.cylinders.words b r i) (B.cylinders.words b r (i+1))
      s x k N δ := by
  refine within_sheet B b r hq hz hv ht ?_
  intro d hdk f hf
  obtain ⟨h₀,h₁,h₂⟩ := hc d hdk f hf
  exact (block_estimate (table q hq U) (Meet.Taylor.kernel hv) hdk
    (independent hv ht hd hs f) (fun y => hf (Meet.Reading.project ht y))
    (output_box hq hz hv he) hw hV hl hD hT h₀ h₁ h₂).trans hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
