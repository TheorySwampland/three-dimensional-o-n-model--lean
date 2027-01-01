module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Terms
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Subword

/-! Restrict both factors in a coefficient reading to the support of its test. -/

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

variable [MeasurableSpace A] [MeasurableSingletonClass A] {q : Letters A}

theorem reading_lift (i : ℤ) (s d : ℕ) (x : X) (h : S ⊆ T)
    (hq : ∀ S y, 0 < entries q S y) (g : (↥S → A) → Direction) :
    coeff d (reading (table q hq T)
      (relative q (B.cylinders.words b r i) s x T) (g ∘ Meet.Reading.project h)) =
    coeff d (reading (table q hq S)
      (relative q (B.cylinders.words b r i) s x S) g) := by
  rw [reading_terms,reading_terms _ _ g]
  refine sum_congr rfl fun j _ => ?_
  exact (subword B b r i s (d-j) x h hq (fun y => coeff j (g y))).symm.trans
    (subword B b r i s (d-j) x (Finset.Subset.refl S) hq (fun y => coeff j (g y)))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
