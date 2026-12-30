module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Sheet.Use

/-! A report can be represented by fixed rows or by rows whose
heights vary. Only the number of height variables affects the choice
of precision. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Sheet

open MeasureTheory StatisticalMechanics Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Recovery.Letter (Sensor)
open Draw (Rebuild)
open Block (width)

variable {A B : Type} [Fintype A] [MeasurableSpace A] [Fintype B] [MeasurableSpace B]
    {c : Site} {L : ℕ}

def FixedTable (ν : Mesh.Grid.Law) (q : ℕ) (d K m δ : ℝ) (P : Sensor A c L) : Prop :=
  ∃ (E I : Type) (_ : MeasurableSpace E) (_ : Fintype I)
    (π : Measure E) (_ : IsProbabilityMeasure π) (X : First E I q d K m c L),
    Nonempty (Rebuild P π (X.rows (boxSum ν (width L))) δ)

def HeightTable (ν : Mesh.Grid.Law) (H : Type) [Fintype H]
    (q : ℕ) (d K m δ : ℝ) (Q : Sensor B c L) : Prop :=
  ∃ (E I : Type) (_ : MeasurableSpace E) (_ : Fintype I)
    (π : Measure E) (_ : IsProbabilityMeasure π) (Y : Second H I q d K c L)
    (g : E → H → unitInterval), MeasurePreserving g π volume ∧
    Nonempty (Rebuild Q π (fun i σ e => Y.rows (boxSum ν (width L)) m i σ (g e)) δ)

variable {ν : Mesh.Grid.Law} {q : ℕ} {d K m δ ε ξ : ℝ} {H : Type} [Fintype H]
    {P : Sensor A c L} {Q : Sensor B c L}

theorem FixedTable.mono (h : FixedTable ν q d K m δ P) (hδ : δ ≤ ξ) : FixedTable ν q d K m ξ P := by
  obtain ⟨E,I,hE,hI,π,hπ,X,⟨R⟩⟩ := h
  exact ⟨E,I,hE,hI,π,hπ,X,⟨R.mono hδ⟩⟩

theorem HeightTable.mono (h : HeightTable ν H q d K m δ Q) (hδ : δ ≤ ξ) :
    HeightTable ν H q d K m ξ Q := by
  obtain ⟨E,I,hE,hI,π,hπ,Y,g,hg,⟨R⟩⟩ := h
  exact ⟨E,I,hE,hI,π,hπ,Y,g,hg,⟨R.mono hδ⟩⟩

theorem Valid.pair [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    (h : Valid ν ε δ H q d K m L) (hP : FixedTable ν q d K m δ P)
    (hQ : HeightTable ν H q d K m δ Q) : Everywhere (P.pair Q) ε := by
  obtain ⟨E,I,hE,hI,π,hπ,X,⟨R⟩⟩ := hP
  obtain ⟨U,J,hU,hJ,ρ,hρ,Y,g,hg,⟨T⟩⟩ := hQ
  exact h X Y hg R T

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Sheet
end
