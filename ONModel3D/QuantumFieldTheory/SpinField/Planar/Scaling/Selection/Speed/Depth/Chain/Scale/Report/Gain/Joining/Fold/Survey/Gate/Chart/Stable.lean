module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Chart.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Chart.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Walk

/-! Use the actual probe map in the common scene at every allowed epoch. This bound is independent of which earlier records were inspected. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset StatisticalMechanics MeasureTheory NonGaussian
open Experiment (Layout)
open Shield.Layer (Issue Sensor Bias Target)
open Shield.Layer.Sensor (board)
open Shield.Layer.Spot (probes Priced)
open Shield.Raw (Weight Draw hits)
open History (Stage Disclosure)
open Recovery.Letter (Word)
open Frontier (Ordered Batch moment)
open Real (exp)
open scoped Classical

variable {m n ℓ N M R i j v w : ℕ} {L : Layout m} {o : Space} {z : Site}
    {B U : Type} [Fintype B] [Fintype U] [MeasurableSpace B] [MeasurableSpace U]
    [MeasurableSingletonClass B] [MeasurableSingletonClass U]
    [Nonempty B] [Nonempty U]
    {σ : Sensor L} {b : U → B}
    {s : List (Stage (Word B m × U))} {mask : Issue L s.length → Prop}
    {d k m₀ : ℕ} {α δ β : ℝ}
    {μ ν : Weight L.region (L.State B U)} {ξ : ProbabilityMeasure (SpinConfiguration 2)}
    {K : Ordered L.Index (L.letter B U) (Pattern 2 L.region)} {fee : Bias (board σ b)}
    {h e : ℕ}

namespace Scene

def Stable (g : Scene L ℓ N v R o σ)
    (s : List (Stage (Word B m × U))) (b : U → B)
    (c : Choice R (ranks s.length R) m₀ α δ β)
    (mask : Issue L s.length → Prop) (k d : ℕ)
    (μ ν : Weight L.region (L.State B U)) :=
  ∀ {a : ℕ} {I}, Batch (Zoom.ledger g c mask k d) a I →
    moment μ.law (hits (probeAt g s b c mask k d μ ν) (theta R)) I ≤ (gain R δ)^I.card

variable [MeasurableSpace.CountableOrCountablyGenerated
    (Draw L.region (L.State B U)) (Draw L.region (L.State B U))]
    [IsProbabilityMeasure μ.law] [IsProbabilityMeasure ν.law]

set_option maxHeartbeats 1800000 in
theorem stable (g : Scene L ℓ N v R o σ)
    (c : Choice R (ranks s.length R) m₀ α δ β)
    (hd : Jump m R (ranks s.length R) m₀ d)
    (hc : Disclosure (b ∘ Prod.snd) s) (hξ : IsFreeBoundaryState betaChi ξ)
    (hk : (board σ b).Feeds K)
    (hp : Priced (s := s) (g.dossier d mask) (Zoom.ledger g c mask k d) fee ξ K μ ν)
    (ha : Estimates (s := s) (g.dossier d mask) σ b (Zoom.ledger g c mask k d) μ ν
      (theta R) (exp (-(β*R))) (gain R δ)) :
    g.Stable s b c mask k d μ ν := by
  let F := folder c g.positive g.raised mask
  let D := course F (N-k) (N+1-d)
  have ho : g.Order mask D := g.order_at c mask _ _
  let u := g.room d ho (Nat.zero_le R)
  let E := renewal c g.positive (g.raised (n := s.length)) mask
    (fun i => i.property.1) hd
  have hs : Priced (s := s) (g.dossier d mask) D fee ξ K μ ν :=
    ⟨hp.tilted,hp.base,hp.scalar,hp.lower⟩
  obtain ⟨A₀,n₀,hr⟩ := ha.reserve
  intro a I hb
  refine Shield.Layer.Spot.sparse_batch (T := Query L s.length ℓ N v R o) (A := L.Index)
    (Y := directory L ℓ N g.positive) (F := F) (M := g.mesh mask) (s := s)
    (L := L) (q := g.dossier d mask) (σ := σ) (b := b) (pivot := N-k)
    (last := N+1-d) (μ := μ) (ν := ν) (n := v) c E u hs hc hξ hk
    (fun _ => g.fits _) (g.positive_level c mask) (g.plan_height c mask)
    ?_ hr (fun C => (ha.lists C).1) (fun C => (ha.lists C).2) ha.first hb
  exact fun i hi => g.repeatAt b hc ho hd i (g.plan_stop c mask i hi) _

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
