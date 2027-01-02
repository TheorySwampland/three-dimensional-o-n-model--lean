module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Chart.Route

/-! Store the verified sparse estimate together with the neutral deletion and price data obtained on that very scene. No further change of weights is needed for individual inspections. -/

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

open Raw.Gate (Bundle)
open Frontier (reading total)
open Joining.Projection (costAt)

variable {g : Scene L ℓ N v R o σ} {c : Choice R (ranks s.length R) m₀ α δ β}
    {t₀ : ℕ}

open Raw (Evidence)
open Raw.Gate (Route ringLetters Recorded)
open Shield.Layer (rangeTo)
open Shield.Layer.Spot (panel)
variable {u : MeshScale m} {S : Set Space} {ε : ℝ}
    {f : Scene L ℓ (h+1) v R (axis 1 z) σ}

structure Certified (g : Scene L ℓ N v R o σ) (s : List (Stage (Word B m × U))) (b : U → B)
    (c : Choice R (ranks s.length R) m₀ α δ β) (k d : ℕ)
    (μ ν : Weight L.region (L.State B U)) : Prop where
  stable : g.Stable s b c (maskAt L s.length) k d μ ν
  disclosed : Disclosure (b ∘ Prod.snd) s
  data : ∃ (ξ : ProbabilityMeasure (SpinConfiguration 2))
      (K : Ordered L.Index (L.letter B U) (Pattern 2 L.region))
      (fee : Bias (board σ b)),
    IsFreeBoundaryState betaChi ξ ∧ (board σ b).Feeds K ∧
    Nonempty (Shield.Layer.Delete.Neutral (rangeTo L N) μ ξ K fee) ∧
    Priced (s := s) (g.dossier d (maskAt L s.length))
      (Zoom.ledger g c (maskAt L s.length) k d) fee ξ K μ ν

theorem Certified.inspect (hc : f.Certified s b c k d μ ν)
    (p : f.Plan c k d e t₀)
    (he : e ≤ v) (hv : 512*span R (ranks s.length R) m₀ ≤ v)
    (hε : costAt (decay R (ranks s.length R) m₀) (coefficient α) v ≤ ε)
    (hu : u.Clear (h+1) v R (axis 1 z) S)
    {X : L.State B U → ℝ} (hx : Frontier.Bounded (fun y : Draw L.region (L.State B U) => X y.2))
    (ht : (Raw.Gate.ports L b h (Trace.window v z)).Test
      (Trace.window e z) (Trace.window v z)
      (ringLetters L b h (Trace.window v z \ Trace.window e z)) X id) :
    let D := Evidence.record (ringLetters L b h (Trace.window v z \ Trace.window e z))
    Route μ ((u.reserve ℓ σ b S).prior D) D (X ∘ Prod.snd) (f.alerts s b c p μ ν).score ε := by
  obtain ⟨ξ,K,fee,hξ,hk,⟨hn⟩,hp⟩ := hc.data
  exact f.inspect_ring c p hc.disclosed hξ hk hn hp he hv hε hu hx ht

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
