module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Physical

/-! At every outer index select an independent diagonal of large accepted
windows. The tested depth is given in advance and may grow arbitrarily slowly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter MeasureTheory Reference Carrier
open StatisticalMechanics NonGaussian
open UniqueCFT.Report (Law)
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (combine extent)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open LayerBridge.Exterior (read)
open scoped Classical Topology

variable {A : Type} [Fintype A] [Nonempty A] {m i k N : ℕ} {ι : Type}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {l : Filter ι}
    {H : Word A m → Law A} {β : Group3 →* Equiv.Perm A}

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {r : Tier.Route A (Word A m)} {κ η : ℝ} {u : ι → Sample A m}
    {K : ι → ℕ → Site → Word A m → Law A}

open Critical
open Carrier.Spin.Drive (Spans)
open Recovery.Layer.Band.Tree (grouped child)
open Translation (Tilt)
open Profile (Aligned)
variable {S : LatticeFamily} {Q : FieldLaw 2} {p : RealTest}
    {w : ℕ → Letters A} {L : ℕ} {P : ∀ i, Sensor A 0 (Chain.radius m L i)}
    {d : ℕ × ℕ → ℕ} {o k : ℕ → ℕ → ℕ} {s : ℕ → ℕ}
    {c : ∀ j, Profile ν r κ η (d j)}
    {τ δ D : ℝ} {T : ℕ → Tilt (Word A m)}
    {h : ∀ n, (T n).Disk δ D} {ht : |τ| < δ}

namespace Reading

structure Chosen (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (p : RealTest) (Q : FieldLaw 2) (L : ℕ)
    (d : ℕ × ℕ → ℕ) (c : ∀ j, Profile ν r κ η (d j))
    (w : ℕ → Letters A) (P : ∀ i, Sensor A 0 (Chain.radius m L i))
    (o k : ℕ → ℕ → ℕ) : Prop where
  steps : ∀ᶠ i in Chain.axis ν S p Q m L, P (i+1) = Tier.coarse (grouped (P i) m) r.kernel
  spans : ∀ n, Spans (Chain.axis ν S p Q m L) atTop (o n) (k n)
  room : ∀ n i, i+d (n,i)+1 ≤ k n i
  aligned : ∀ n, ∀ᶠ i in atTop, Aligned w P (c (n,i)) (o n i) (i+d (n,i)+1)

theorem choose {F : Filter ι} [F.NeBot] [(Chain.axis ν S p Q m L).IsCountablyGenerated]
    {O K' : ι → ℕ}
    (ha : Spans (Chain.axis ν S p Q m L) F O K') (hK : Tendsto K' F atTop)
    (hr : ∀ᶠ i in Chain.axis ν S p Q m L, Reported ν (w i) (P i) κ η)
    (hs : ∀ᶠ i in Chain.axis ν S p Q m L,
      P (i+1) = Tier.coarse (grouped (P i) m) r.kernel ∧ r.Valid (grouped (P i) m) η)
    (d : ℕ × ℕ → ℕ) {B : ℕ → ℕ → ℕ → Prop}
    (hb : ∀ n i, ∀ᶠ j in Chain.axis ν S p Q m L, B n i j) :
    ∃ (o k : ℕ → ℕ → ℕ) (c : ∀ j, Profile ν r κ η (d j)),
      Chosen ν S p Q L d c w P o k ∧ ∀ n i, B n i (o n i+(d (n,i)+1)) := by
  choose o k c he using fun n => Profile.schedule ha hK hr hs (fun i => d (n,i)) (hb n)
  exact ⟨o,k,(fun j => c j.1 j.2),
    ⟨hs.mono (fun _ h => h.1),fun n => (he n).1,fun n => (he n).2.2.1,
      fun n => (he n).2.2.2.2.2⟩,fun n => (he n).2.2.2.1⟩

end Reading

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
