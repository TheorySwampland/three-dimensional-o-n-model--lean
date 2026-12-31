module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Geometry.Chosen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Offset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical.System
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive.Adjacent

/-! The physical interval provides genuine steps for the jet
recursion and convergence of each fixed offset to the base law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet

open Filter MeasureTheory Reference Critical
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Coarsened)
open Chain.Scale.Report.Gain.Carrier.Contact (Words)
open Letter.Packet.Field (Model)
open Word.Arm (Sampling)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m L N : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {ε κ δ η : ℝ}
    {g : Filter ℕ} {w : ℕ → ℝ} {q : ℕ → Letters A} {p : Letters A}
    {R S a : ℕ → ℕ}

theorem middle (h : Geometry.Chosen ν hc ε κ L g w q N R S a) :
    ∀ᶠ s in g, chain q (a s) (R s) = Chain.Scale.Report.layers q s 0 := by
  filter_upwards [h.positions] with s hs
  rw [chain,hs,Chain.Scale.Report.layers]
  simp [move]

theorem words (h : Geometry.Chosen ν hc ε κ L g w q N R S a) (hw : Words g q p)
    (j : ℤ) : Words g (fun s => chain q (a s) (Cylinder.index R j s)) p := by
  have ht : Tendsto (fun s => a s+(Cylinder.index R j s+1)) g g := by
    refine tendsto_iff_forall_eventually_mem.mpr fun U hU => ?_
    filter_upwards [h.spans (fun s => s ∈ U) hU,Cylinder.inside h.hr j] with s hs hi
    exact hs _ (by have := hi.room; omega)
  exact fun V x => (hw V x).comp ht

theorem steps [Nonempty A] (h : Geometry.Chosen ν hc ε κ L g w q N R S a)
    (hh : ∀ i, Homogeneous (q i))
    (he : ∀ᶠ i in g, Coarsened ν hc κ δ (q i) (q (i+1))) (hd : δ ≤ η) :
    ∀ᶠ s in g, ∀ i < 2*R s,
      Update.Ring.Step ν hc (chain q (a s) i) (chain q (a s) (i+1)) η := by
  filter_upwards [h.spans _ he,h.windows] with s hs hw i hi
  obtain ⟨J,P,O,hp,ho,he⟩ := hs (i+1) (by omega)
  refine ⟨hh (a s + (i+1)),((hw i 1 hi).step 0 one_pos).2,J,P,O,κ,δ,hd,hp,?_,he⟩
  simpa only [chain,Nat.add_assoc] using ho

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet
end
