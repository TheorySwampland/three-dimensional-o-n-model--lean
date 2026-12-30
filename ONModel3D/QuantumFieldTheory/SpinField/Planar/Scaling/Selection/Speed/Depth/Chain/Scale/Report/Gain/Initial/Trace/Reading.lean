module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Occurrence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Wash.Rounds

/-! Physical readings with a common half turn, their limits, and finite intervals supporting both the history construction and the flip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Finset Filter Meet MeasureTheory StatisticalMechanics Reference
open Carrier.Tier (Route coarse duo Masks)
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Restart (Repeated)
open UniqueCFT.Report (Law)
open scoped Classical Topology
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] {ν : ProbabilityMeasure Ω}
    {e : A ≃ A} {p : Letters A} {ι : Type} {l : Filter ι} {v : ι → Letters A}

def ReadLimit (ν : ProbabilityMeasure Ω) (e : A ≃ A) (p : Letters A) : Prop :=
  ∃ f : Filter (Letters A), f.NeBot ∧ Approaches f id p ∧ ∀ᶠ x in f, Read ν e x

theorem ReadLimit.of_tendsto [l.NeBot] (a : Approaches l v p)
    (h : ∀ᶠ i in l, Read ν e (v i)) : ReadLimit ν e p := by
  refine ⟨l.map v,inferInstance,fun S x => ?_,?_⟩
  · exact fun _ hs => a S x hs
  exact h

theorem ReadLimit.of_read (a : Read ν e p) : ReadLimit ν e p :=
  ReadLimit.of_tendsto (l := pure ()) (v := fun _ => p)
    (fun _ _ => tendsto_const_nhds) (Eventually.of_forall fun _ => a)

theorem read_sensor [MeasurableSingletonClass A] {L : ℕ} {P : Sensor A 0 L}
    (h : Flips P e) (ν : ProbabilityMeasure Ω) : Read ν e (signalLaw ν P) :=
  ⟨0,L,P,h,fun N x => (signal_entries ν P (box N) x).symm⟩

theorem ReadLimit.flip (a : ReadLimit ν e p) {β : ℝ} (hν : IsFreeBoundaryState β ν)
    {N : ℕ} (y : Word A N) : entries p (box N) (fun i => e (y i)) = entries p (box N) y := by
  obtain ⟨f,hf,hp,hr⟩ := a
  exact tendsto_nhds_unique ((hp (box N) _).congr' (hr.mono fun _ hx => hx.flip hν y))
    (hp (box N) y)

variable [Nonempty A] [MeasurableSingletonClass A] {m K j k : ℕ}
    {r : Route A (Word A m)} {η κ : ℝ}

def Ready (ν : ProbabilityMeasure Ω) (m : ℕ) (r : Route A (Word A m)) (η κ : ℝ)
    (e : A ≃ A) (K : ℕ) (p : ℕ → Letters A) : Prop :=
  Backed ν m r η κ K p ∧ ∀ i ≤ K, ReadLimit ν e (p i)

theorem Ready.interval {p : ℕ → Letters A} (a : Ready ν m r η κ e K p) (hj : j+k ≤ K) :
    Ready ν m r η κ e k (fun i => p (j+i)) :=
  ⟨a.1.interval hj,fun _ hi => a.2 _ (by omega)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
