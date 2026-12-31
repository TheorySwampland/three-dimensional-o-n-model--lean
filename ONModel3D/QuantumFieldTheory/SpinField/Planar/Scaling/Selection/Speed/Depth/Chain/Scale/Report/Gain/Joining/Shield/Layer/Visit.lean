module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Available
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Laws

/-! The active branch of a posterior sweep on the complete private
history. Its assumptions concern only the order of the local
issues and preservation of the initial evidence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer

open Finset
open Raw (Draw Evidence Probe Weight)
open Frontier.Letter.Physical (daughter extract common feed stopped)
open Experiment (Layout)
open Recovery.Letter (Word)
open scoped Classical

variable {B U : Type} {m : ℕ} {L : Layout m} {b : U → B}
    {x y : Draw L.region (L.State B U)} {i j : L.Index}
    {z : ↥L.nodes}


open Sensor (board parent pins children label cell pixel)
open History (Stage grade Disclosure)

variable {σ : Sensor L} {s : List (Stage (Word B m × U))}
    {T : Type} {t : T}
open Issue (one source)
open StatisticalMechanics
open Raw.Exchange (Correct Access Within Free beyond)
open March (Zone Spacing Next)
open Shield.Tree (Balls)

namespace Spot

variable (q : T → Spot L s.length) (σ : Sensor L) (b : U → B)

open MeasureTheory NonGaussian
open Raw.Exchange (splice Carries)
open Frontier (Ordered)
open scoped ENNReal

variable [Fintype B] [Fintype U] [MeasurableSpace B] [MeasurableSpace U]
    [MeasurableSingletonClass B] [MeasurableSingletonClass U]
    [Nonempty B] [Nonempty U]
    {K : Ordered L.Index (L.letter B U) (Pattern 2 L.region)}
    {d : Bias (board σ b)}
    {μ ν : Weight L.region (L.State B U)}
    {ξ : ProbabilityMeasure (SpinConfiguration 2)}
    {w : T → Weight L.region (L.State B U)}
    {D : Frontier.Layout T}

variable {σ b q}
    {E : Type} [MetricSpace E] {G : Balls T E} {Z : Zone G} {J F : Evidence (L.State B U)}
    {θ r l : ℝ} {a : Draw L.region (L.State B U)} {Y : Type} {y₀ : Draw L.region (L.State B U) → Y}
    {h : Sweep.State T}

structure Visit (q : T → Spot L s.length) (σ : Sensor L) (b : U → B)
    (Z : Zone G) (D : Frontier.Layout T) (J F : Evidence (L.State B U)) (t : T) : Prop where
  access : Access (Λ := L.region) J ((q t).known σ b s) (q t).raw (q t).tree
  previous : ∀ j, Raw.earlier Z D t j → source (q j).home ∈ (q t).tree →
    (q j).home ∈ (q t).past
  mothers : ∀ j ∈ (q t).mothers, supplied q σ b Z D t F j
  past : ∀ j ∈ (q t).past, available q σ b Z D t F j

variable [Fintype T]

theorem Visit.ready (v : Visit q σ b Z D J F t)
    (hc : Disclosure (b ∘ Prod.snd) s)
    (hξ : IsFreeBoundaryState betaChi ξ) (hk : (board σ b).Feeds K)
    (hq : (q t).Fits σ) (e : Local σ b (q t) ξ K μ (w t))
    (ha : ∀ j, D.apart t j → Apart (q j) (q t)) (hb : F.Adds J)
    (hs : Spacing Z D) (ho : March.Ordered Z h) (ht : Next Z h t)
    (hp : Raw.Pair (panel σ b s q) (Raw.hits (probes σ b s q w) θ) J F a a h x y) :
    Nonempty (Raw.Ready (panel σ b s q) J F h x y t (probes σ b s q w) μ) := by
  convert (correct hξ hk hq e).at_next (free q σ b hq ha v.previous)
    hs ho ht v.access hb (prefix_adds hc v.mothers v.past) hp using 2

theorem screen (hc : Disclosure (b ∘ Prod.snd) s)
    (hξ : IsFreeBoundaryState betaChi ξ) (hk : (board σ b).Feeds K)
    (hq : ∀ i, (q i).Fits σ) (he : ∀ i, Z.use i → Local σ b (q i) ξ K μ (w i))
    (ha : ∀ i j, D.apart i j → Apart (q j) (q i)) (hb : F.Adds J)
    (hs : Spacing Z D)
    (hv : ∀ i, Z.use i → l < dist Z.z (G.center i) →
      dist Z.z (G.center i) ≤ Z.outer + G.radius i/30 → Visit q σ b Z D J F i)
    (hend : ∀ h x y, Raw.Pair (panel σ b s q) (Raw.hits (probes σ b s q w) θ) J F a a h x y →
      March.Legal Z r h → March.Closed Z h → (∀ p, dist Z.z p ≤ l → March.Inside Z h p) →
      Frontier.Compare (μ.posterior ((panel σ b s q).stage J h) x)
        (μ.posterior ((panel σ b s q).stage F h) y) y₀ 0) :
    Raw.Screen Z D r l (panel σ b s q) (probes σ b s q w) μ J F a a θ y₀ where
  reveals i := (q i).wall σ b (w i) (hq i)
  more _ _ _ hp hl _ i hi hd :=
    (hv i hi.use hd hi.rim).ready hc hξ hk (hq i) (he _ hi.use) (ha i) hb hs hl.toOrdered hi hp
  endgame _ _ _ hp hl _ := hend _ _ _ hp hl

end Spot

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
