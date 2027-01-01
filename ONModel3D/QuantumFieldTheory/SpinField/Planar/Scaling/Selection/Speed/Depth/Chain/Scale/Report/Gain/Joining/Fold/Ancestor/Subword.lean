module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Expense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Private
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Record

/-! Recover the actual moving coefficients on every smaller output set by testing the same pair of full records. -/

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

omit [Nonempty A] in
theorem subword (i : ℤ) (s d : ℕ) (x : X) (h : S ⊆ T)
    (hq : ∀ S y, 0 < entries q S y) (f : (↥S → A) → ℝ) :
    ∑ y, f y * B.cylinders.words b r i S y s d (fun _ => x) =
      coeff d (reading (table q hq T)
        (relative q (B.cylinders.words b r i) s x T)
        (fun y => C (f (Meet.Reading.project h y)))) := by
  rw [reading,coefficient_read _ _ (fun y => f (Meet.Reading.project h y))]
  exact read_full B b r i s d x h (hq T) f

theorem transfer_read (i : ℤ) (s d : ℕ) (x : X) (hv : K.support T ⊆ U)
    (ht : S ⊆ T) (hq : ∀ S y, 0 < entries q S y) (f : (↥S → A) → ℝ) :
    ∑ y, (∑ w, (K.block S y).mass w * f w) *
      B.cylinders.words b r i (K.support S) y s d (fun _ => x) =
      coeff d (reading (table q hq U)
        (relative q (B.cylinders.words b r i) s x U)
        (fun y => C ((Meet.Taylor.kernel hv y).mean (f ∘ Meet.Reading.project ht)))) := by
  have hs : K.support S ⊆ U := by
    intro y hy
    obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp hy
    exact hv (mem_biUnion.mpr ⟨j,ht hj,hj'⟩)
  have he : (fun y => C ((Meet.Taylor.kernel hv y).mean (f ∘ Meet.Reading.project ht))) =
      (fun y => C ((K.block S (Meet.Reading.project hs y)).mean f)) :=
    funext fun y => congrArg C (fine_read hv ht hs y f)
  rw [he]
  exact subword B b r i s d x hs hq (fun y => (K.block S y).mean f)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
