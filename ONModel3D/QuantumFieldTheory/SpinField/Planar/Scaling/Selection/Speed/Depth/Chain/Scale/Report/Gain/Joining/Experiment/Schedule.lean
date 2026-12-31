module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Diagonal

/-! Construct a full sequence of profiles for any prescribed raw depths.
Leave an increasing number of additional levels above each observed cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Filter Finset MeasureTheory Reference Carrier
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (one grouped combine extent power)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {B : Type} [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {m n L : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {r : Tier.Route B (Word B m)}
    {κ η : ℝ}

open Carrier.Spin.Drive (Spans)

variable {ι : Type} {l : Filter ℕ} {F : Filter ι} {a K : ι → ℕ}
    {p : ℕ → Letters B} {P : ∀ i, Sensor B 0 (Chain.radius m L i)}

namespace Profile

theorem schedule [F.NeBot] [l.IsCountablyGenerated] (h : Spans l F a K)
    (hK : Tendsto K F atTop)
    (hr : ∀ᶠ i in l, Reported ν (p i) (P i) κ η)
    (hs : ∀ᶠ i in l, P (i+1) = Tier.coarse (grouped (P i) m) r.kernel ∧
      r.Valid (grouped (P i) m) η)
    (d : ℕ → ℕ) {T : ℕ → ℕ → Prop} (ht : ∀ n, ∀ᶠ i in l, T n i) :
    ∃ (o t : ℕ → ℕ) (x : ∀ n, Profile ν r κ η (d n)),
      Spans l atTop o t ∧ Tendsto t atTop atTop ∧ (∀ n, n+d n+1 ≤ t n) ∧
      (∀ n, T n (o n+(d n+1))) ∧ (∀ n, ∃ i, Aligned p P (x n) i (n+d n+1)) ∧
      ∀ᶠ n in atTop, Aligned p P (x n) (o n) (n+d n+1) := by
  obtain ⟨o,t,ho,hk,hb,hs'⟩ := diagonal h hK d ht
  obtain ⟨x,hx,he⟩ := select ho hk hr hs (fun _ => 0) d (fun n => n+d n+1)
    (fun n => by omega) (.of_forall fun n => by have := hb n; omega)
  refine ⟨o,t,x,ho,hk,hb,fun n => hs' n _ (by have := hb n; omega),hx,?_⟩
  simpa only [add_zero] using he

end Profile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
