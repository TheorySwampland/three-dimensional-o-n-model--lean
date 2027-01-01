module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Calibrated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Division.Joint

/-! Pull back exact second moments under one measure-preserving map, including the partially changed exterior product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore

open Critical Reference MeasureTheory Filter Finset
open Recovery.Letter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (Index referenceMass shell thickness)
open Network.Flow (Frame)
open Network.Flow.Mark (Book)
open Contact (marks stationaryPoint)
open Meet.Weight (start)
open Meet.Marker (word rest Second)
open Meet.Calibration (normalized)
open scoped Classical Topology
open Chain.Scale.Report.Gain


variable {Ω Ξ I : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {ν : Measure Ω}
    {μ : Measure Ξ} {π : Ξ → Ω} {f q : I → Ω → ℝ} {B D : ℝ}

theorem second {X : Ω → ℝ} (hπ : MeasurePreserving π μ ν) (h : Second ν X B) :
    Second μ (X ∘ π) B :=
  ⟨h.1.comp_measurePreserving hπ,
    (Joining.Division.pull hπ h.1.integrable_sq.aestronglyMeasurable).trans_le h.2⟩

theorem word_measurable (he : ∀ i, Second ν (f i - q i) D)
    (hs : ∀ S, Second ν (word S f) (B^S.card)) (S : Finset I) :
    AEStronglyMeasurable (word S q) ν := by
  induction S using Finset.induction_on with
  | empty =>
    rw [show Meet.Marker.word ∅ q = fun _ => (1:ℝ) from funext fun _ => prod_empty]
    exact aestronglyMeasurable_const
  | @insert i S hi ih =>
    have hf : MemLp (f i) 2 ν := by
      have he' := (hs {i}).1
      rwa [show Meet.Marker.word {i} f = f i from funext fun _ => prod_singleton _ _] at he'
    have hq : MemLp (q i) 2 ν := by simpa only [sub_sub_cancel] using hf.sub (he i).1
    rw [show Meet.Marker.word (insert i S) q = q i * Meet.Marker.word S q from
      funext fun x => prod_insert hi]
    exact hq.aestronglyMeasurable.mul ih

theorem second_rest [DecidableEq I] {S T : Finset I} {i : I} (hπ : MeasurePreserving π μ ν)
    (h : Second ν (rest S T i f q) B) :
    Second μ (rest S T i (fun l => f l ∘ π) (fun l => q l ∘ π)) B := by
  have he : rest S T i (fun l => f l ∘ π) (fun l => q l ∘ π) = rest S T i f q ∘ π := by
    funext x
    exact prod_congr rfl fun l _ => by by_cases hl : l ∈ T <;> simp [Meet.Marker.mix,hl]
  rw [he]
  exact second hπ h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
