module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Chart.Warning
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Chart.Guard

/-! The inspection compares a central test to the same short word even after adding all raw information exterior to the current annulus. -/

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

set_option maxHeartbeats 1800000 in
theorem inspect_ring (f : Scene L ℓ (h+1) v R (axis 1 z) σ)
    (c : Choice R (ranks s.length R) m₀ α δ β)
    (p : f.Plan c k d e t₀)
    (hc : Disclosure (b ∘ Prod.snd) s) (hξ : IsFreeBoundaryState betaChi ξ)
    (hk : (board σ b).Feeds K)
    (hn : Shield.Layer.Delete.Neutral (rangeTo L (h+1)) μ ξ K fee)
    (hp : Priced (s := s) (f.dossier d (maskAt L s.length))
      (Zoom.ledger f c (maskAt L s.length) k d) fee ξ K μ ν)
    (he : e ≤ v) (hv : 512*span R (ranks s.length R) m₀ ≤ v)
    (hε : costAt (decay R (ranks s.length R) m₀) (coefficient α) v ≤ ε)
    (hu : u.Clear (h+1) v R (axis 1 z) S)
    {X : L.State B U → ℝ} (hx : Frontier.Bounded (fun y : Draw L.region (L.State B U) => X y.2))
    (ht : (Raw.Gate.ports L b h (Trace.window v z)).Test
      (Trace.window e z) (Trace.window v z)
      (ringLetters L b h (Trace.window v z \ Trace.window e z)) X id) :
    let D := Evidence.record (ringLetters L b h (Trace.window v z \ Trace.window e z))
    Route μ ((u.reserve ℓ σ b S).prior D) D (X ∘ Prod.snd) (f.alerts s b c p μ ν).score ε := by
  have := Menu.generated_chart (Λ := L.region) (W := L.State B U)
  let mask := maskAt L s.length
  let F := folder c f.positive f.raised mask
  let V := probeAt f s b c mask k d μ ν
  have ho := f.order_at c mask (h+1-k) (h+1+1-d)
  let U₀ := f.room d ho (Nat.zero_le R)
  have hs : Priced (s := s) (f.dossier d mask) (f.sector c k d) fee ξ K μ ν :=
    ⟨hp.tilted,hp.base,hp.scalar,hp.lower⟩
  let τ := Raw.Gate.target s b f.present_all
  have h₀ : τ.Outer := Raw.Gate.outer f.present_all
  have hh := hu.earlier (d := d) (m₀ := m₀) f τ h₀ hc he ho (zero_le_one.trans c.big)
  have hreg := F.register (h+1-k) (h+1+1-d) (Mesh.capacity R (ranks s.length R) (2*m₀))
    (m := m₀) (le_max_left _ _)
  have hbound := wide_horizon (Nat.cast_nonneg v) (zero_lt_one.trans_le c.big) c.long
    (f.plan_zero c mask hv)
  refine Raw.Gate.inspect (V := V) (P := panel σ b s (f.dossier d mask))
    (c.budget (f.mesh mask)) p (Nat.cast_nonneg _) hreg hbound
    ((charge_path c v).trans hε) (fun i => (V i).bounded_hit _)
    ((u.reserve ℓ σ b S).more _) hx ?_
  exact fun x => hh.screen U₀ hs hc hξ hk (fun _ => f.fits _) hn ht

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
