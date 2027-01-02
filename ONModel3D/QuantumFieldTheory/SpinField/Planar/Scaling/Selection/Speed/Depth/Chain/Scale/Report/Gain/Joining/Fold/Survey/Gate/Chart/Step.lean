module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Walk

/-! Retain the full sparse batch estimate from the physical exploration. It applies both to one path at the initial epoch and to the union of paths above that epoch. -/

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

open Shield.Lattice (Mesh Space Archive Folder Choice Renewal course ratio theta gain
  span outer decay coefficient)
open Real (exp)
variable {σ b q}
    {A : Type} [Fintype T] [Fintype A] [DecidableEq A]
    {r₀ k n l R m₀ pivot last N : ℕ} {c p α δ β A₀ : ℝ}
    {M : Mesh T R k} {u : ScaleMap M c r₀} {Y : Archive A}
    {F : Folder M Y p (ratio k (R^2) m₀)}
    {z : Space} {j : Site} {use : T → Prop} {Q : Ports (L.State B U)}
    [MeasurableSpace.CountableOrCountablyGenerated
      (Draw L.region (L.State B U)) (Draw L.region (L.State B U))]
    [IsProbabilityMeasure μ.law] [IsProbabilityMeasure ν.law]
open Shield.Lattice (plan local_step)

set_option maxHeartbeats 900000 in
theorem sparse_batch (c₀ : Choice R k m₀ α δ β) (e : Renewal F)
    (g : Room q M u (course F pivot last))
    (h : Priced q (course F pivot last) d ξ K μ ν)
    (hc : Disclosure (b ∘ Prod.snd) s) (hξ : IsFreeBoundaryState betaChi ξ)
    (hk : (board σ b).Feeds K) (hq : ∀ i, (q i).Fits σ)
    (hs : ∀ i, 0 < F.level i) (hw : ∀ i, 2*M.width i ≤ F.height (F.level i))
    (hr : ∀ i, F.level i ≤ last → Repeat q σ b (M.middle (e.use i) i) (course F pivot last)
      (M.limit i) (11*M.width i/30) i (reweight (course F pivot last) μ ν))
    (h₀ : Frontier.Reserve (Zoom.onPath M (plan F pivot last n) (span R k m₀)) μ.law ν.law (gain R δ) A₀ N)
    (hd : ∀ C, Frontier.Deep
      (Raw.survey (probes σ b s q (reweight (course F pivot last) μ ν)) (theta R) C)
      (Zoom.onPath M (plan F pivot last n) (span R k m₀)) μ.law ν.law (exp (-(β*R))) (gain R δ))
    (ha : ∀ C, Frontier.Sparse
      (Raw.survey (probes σ b s q (reweight (course F pivot last) μ ν)) (theta R) C)
      (Zoom.onPath M (plan F pivot last n) (span R k m₀)) μ.law ν.law (exp (-(β*R))) (gain R δ))
    (hf : ∀ i, F.level i ≤ last →
      (∫ x, (probes σ b s q (reweight (course F pivot last) μ ν) i).first x
        ∂(reweight (course F pivot last) μ ν i).law) ≤ exp (-(β*R)))
    {a : ℕ} {I : Finset T} (hb : Frontier.Batch
      (Zoom.onPath M (plan F pivot last n) (span R k m₀)) a I) :
    Frontier.moment μ.law
      (Raw.hits (probes σ b s q (reweight (course F pivot last) μ ν)) (theta R)) I ≤
      (gain R δ)^I.card := by
  let W := reweight (course F pivot last) μ ν
  let V := probes σ b s q W
  let C := e.alarm c₀ pivot last
  refine Frontier.sparse_hits (X := Raw.survey V (theta R) C) (B := 8/theta R)
    h₀ (hd C) (fun i => (V i).bounded_hit _) (ha C) ?_ hb
  intro i hi
  refine Zoom.trail_step (L := plan F pivot last n) (hs i)
    (fun _ hh _ ht => (e.within c₀ pivot last hh ht).2) ?_
  refine local_step (L := course F pivot last) (zero_lt_one.trans_le c₀.big).le (hs i)
    (hw i) (fun _ hh _ ht => (e.within c₀ pivot last hh ht).2) ?_
  refine e.step c₀ pivot last (V := V) (P := panel σ b s q) hi (reference i) (hf i hi)
    (boundary (θ := theta R) (C := C) (D := course F pivot last)
      hξ hk hq (h.initial i) (fun _ hj => g.apart hj) ?_) ?_
  · intro S hS t ht
    obtain ⟨h₁,h₂⟩ := e.within c₀ pivot last hS ht
    exact g.within h₁ h₂
  exact fun _ => repeat_at g h hc hξ hk hq (hr i hi) (e.later i)

end Spot

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
