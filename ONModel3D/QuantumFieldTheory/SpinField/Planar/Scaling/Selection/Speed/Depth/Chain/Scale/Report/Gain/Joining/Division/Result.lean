module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Division.Event

/-! The finite letter division implies conditional independence of
the two magnetic records given the entire open band. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Division

open Filter MeasureTheory Reference Reflect.Readout
open QFTInfra.Foundation
open Recovery.Strong.Magnetic (Window info info_le record)
open Carrier.Spin (joint hidden visible letter word_measurable word_bounded word_integrable)
open scoped Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : FieldLaw 2} {U : ℕ → Sensor (Field 2) A} {q : Letters A}

variable [Nonempty A] {V W B : Set (Point 2)} {L R : ℕ → Set Site} {S : ℕ → Finset Site}

theorem Divides.conditional (h : Divides μ q U V W B L R S)
    (hr : Restores μ U) (hm : Moments μ) :
    Recovery.Separation.Conditional μ V W B := by
  obtain ⟨ρ,hρ,hc⟩ := couple μ U
  intro X Y hX hY hx hy
  refine extend hy (fun Z hz hu => swap (extend ?_ ?_ hY hy)) hX hx
  · exact (show UnitTest Z from ⟨hz.mono (info_le V) le_rfl,hu⟩).two _
  intro F hf hv
  exact swap (h.unit hc hr hm hz hu hf hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Division
