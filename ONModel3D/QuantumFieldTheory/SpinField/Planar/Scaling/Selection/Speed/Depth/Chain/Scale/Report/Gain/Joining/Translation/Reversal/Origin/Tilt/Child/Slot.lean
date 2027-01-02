module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Child.Physical

/-! At the prescribed sites the actual column is the single observed child word with its price. Outside the switched set the column reduces to the original sum of all child words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch.Child

open Finset
open Translation (Tilt)
open Recovery.Letter (Word)
open Mask (pinFactor)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A]
    {m : ℕ} {S U : Finset Site} (T : Tilt (Word A m)) (t : ℝ)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ↥T.zone → Word A m → E)
    (p : ↥S → Word A m) (i : ↥T.zone)

theorem pinned (hs : S ⊆ U) (hi : i.val ∈ S) :
    column T t q (pinFactor p) U i =
      Precision.Chart.price T t i.val (p ⟨i.val,hi⟩) • q i (p ⟨i.val,hi⟩) := by
  rw [column,sum_eq_single_of_mem (p ⟨i.val,hi⟩) (mem_univ _)]
  · simp [pinFactor,hs hi,hi]
  intro x _ hx
  simp [pinFactor,hi,hx]

theorem free (hi : i.val ∉ S) :
    column T t q (pinFactor p) U i = column T t q (fun _ _ => 1) U i := by
  simp only [column,pinFactor,dite_eq_right hi]

theorem active (hi : i.val ∈ U) :
    column T t q (fun _ _ => 1) U i = ∑ w, Precision.Chart.price T t i.val w • q i w := by
  simp only [column,ite_eq_left hi,mul_one]

theorem dormant (hi : i.val ∉ U) :
    column T t q (fun _ _ => 1) U i = ∑ w, q i w := by
  simp only [column,ite_eq_right hi,mul_one,one_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch.Child
end
