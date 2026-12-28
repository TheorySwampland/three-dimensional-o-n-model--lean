module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Record.Definition
public import Mathlib.Probability.Process.Filtration

/-! The finite magnetic records generate exactly the information in the infinite bit stream. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Record

open Critical MeasureTheory

def filtration (b : ℕ → Cut) : Filtration ℕ (inferInstance : MeasurableSpace (Field 2)) where
  seq j := MeasurableSpace.comap (Cell.read b j) inferInstance
  mono' := by
    intro j k hjk
    let trim (r : Cell.Row k) : Cell.Row j := fun i => r (Fin.castLE hjk i)
    exact MeasurableSpace.comap_le_comap_of_eq_comp trim (measurable_of_finite trim) rfl
  le' j := (Cell.measurable_read b j).comap_le

theorem information (b : ℕ → Cut) :
    (⨆ j, filtration b j) = MeasurableSpace.comap (bits b) inferInstance := by
  refine le_antisymm (iSup_le fun j => ?_) ?_
  · let trim (r : ℕ → Bool) : Cell.Row j := fun i => r i.val
    have ht : Measurable trim := Measurable.of_eval fun i => measurable_pi_apply i.val
    exact MeasurableSpace.comap_le_comap_of_eq_comp trim ht rfl
  · let : MeasurableSpace (Field 2) := ⨆ j, filtration b j
    apply Measurable.comap_le
    refine Measurable.of_eval fun j => ?_
    have hr : Measurable[filtration b (j + 1)] (Cell.read b (j + 1)) :=
      comap_measurable _
    exact ((measurable_pi_apply (Fin.last j)).comp hr).mono
      (le_iSup (fun k => filtration b k) (j + 1)) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Record
end
