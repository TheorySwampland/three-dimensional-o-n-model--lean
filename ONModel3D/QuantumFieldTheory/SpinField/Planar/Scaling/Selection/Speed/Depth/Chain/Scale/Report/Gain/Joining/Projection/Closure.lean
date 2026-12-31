module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Inspection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Record.Predicted

/-! Pass each fixed-box test through the varying private kernels.
The ports themselves read the same records at every index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection

open Filter Finset MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert project)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Real (exp)
open scoped Classical Topology

open History (Stage Disclosure origin)
open UniqueCFT.Report (Law)
open Recovery.Layer.Band.Tree (combine group)
open Tile (experiment format contain)
open Carrier.Contact (Words)

variable {A B U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] {m n N j L₀ : ℕ} {d D κ δ : ℝ}
    {p : Letters A} {hp : ∀ S y, 0 < entries p S y} {K : Word A m → Law U}
    {b : U → B} {l : List (Stage (Word A m × U))}

variable {ι : Type} {L : Filter ι} {v : ι → Letters A} {H : ι → Word A m → Law U}
    {hv : ∀ i S y, 0 < entries (v i) S y}

omit [Nonempty A] in
theorem experiment_limit (hw : Words L v p)
    (hk : ∀ w u, Tendsto (fun i => (H i w).mass u) L (𝓝 ((K w).mass u)))
    (h : combine n m ≤ N) (x : Tile.Sample A U N n) :
    Tendsto (fun i => (experiment h (hv i) (H i)).mass x) L (𝓝 ((experiment h hp K).mass x)) :=
  (hw _ x.1).mul (tendsto_finsetProd univ fun i _ => hk ((Tile.separate h x.1).1 i) (x.2 i))

omit [Nonempty A] in
theorem Inspected.limit [L.NeBot] (hw : Words L v p)
    (hk : ∀ w u, Tendsto (fun i => (H i w).mass u) L (𝓝 ((K w).mass u)))
    (h : ∀ᶠ i in L, Inspected (hv i) (H i) b l j L₀ d D) :
    Inspected hp K b l j L₀ d D := by
  constructor
  · intro r R hR hr hrR t u hu
    refine deep_limit (P := fun i => experiment (contain m hR) (hv i) (H i))
      (experiment_limit hw hk (contain m hR)) ?_
    exact h.mono fun _ hi => hi.grade r R hR hr hrR t u hu
  intro w n N hn hw' h₀
  refine deep_limit (P := fun i => historyLaw (hv i) (H i) N) ?_
    (h.mono fun _ hi => hi.last hn hw' h₀)
  exact History.tape_limit (P := fun i => blockTable (v i) (hv i) m N)
    (Q := blockTable p hp m N) (fun y => hw _ ((group A N m).symm y)) hk


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end
