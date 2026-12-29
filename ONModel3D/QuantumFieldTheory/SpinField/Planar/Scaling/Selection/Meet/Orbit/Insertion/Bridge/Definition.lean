module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Separation.Remote

/-! Additional output samples have a conditional mass depending only
on the already recorded outer words of private inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion

open MeasureTheory
open Recovery.Layer.Band Recovery.Layer.Band.Tree
open Separation (history)
open scoped Classical

variable {A H : Type}

def extended (r n j N : ℕ) (p : (Site → H) × (Site → A)) :=
  (word j Prod.snd p,extra n (history r N p.1))

variable [Fintype H] [MeasurableSpace A]
    [MeasurableSpace H] [MeasurableSingletonClass H]

theorem extended_measurable (r n j N : ℕ) :
    Measurable (extended (H := H) (A := A) r n j N) :=
  (word_measurable j measurable_snd).prodMk
    ((measurable_of_finite (extra n)).comp ((Separation.measurable_history _ _).comp measurable_fst))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion
end
