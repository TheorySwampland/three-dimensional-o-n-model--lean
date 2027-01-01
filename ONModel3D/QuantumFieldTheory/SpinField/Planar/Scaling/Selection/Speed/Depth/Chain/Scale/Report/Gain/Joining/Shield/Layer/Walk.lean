module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Restricted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.TrailOpening
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Replacement

/-! Use the same interior march when the initial crossing keeps its
coarse geometric walk through every replacement. -/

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
theorem on_trail (c₀ : Choice R k m₀ α δ β) (e : Renewal F)
    (g : Room q M u (course F pivot last))
    (h : Priced q (course F pivot last) d ξ K μ ν)
    {P : Finset L.Index} (hn : Delete.Neutral P μ ξ K d)
    (hc : Disclosure (b ∘ Prod.snd) s) (hξ : IsFreeBoundaryState betaChi ξ)
    (hk : (board σ b).Feeds K) (hq : ∀ i, (q i).Fits σ)
    (hu : 9*l ≤ 8*n) (hv : 512*span R k m₀ ≤ n)
    (he : F.height 0 ≤ 2*n) (hside : ∀ i, M.side i ≤ 1)
    (hz : ∀ i, dist z (M.center i) ≤ n+10*R)
    (hs : ∀ i, 0 < F.level i) (hw : ∀ i, 2*M.width i ≤ F.height (F.level i))
    (ht : Restricted q σ b (outer M.balls use z n (span R k m₀)) (course F pivot last) n
      (l+2*span R k m₀) Q (Trace.window l j) (Trace.window n j) P)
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
        ∂(reweight (course F pivot last) μ ν i).law) ≤ exp (-(β*R))) :
    Joining.Deep (Raw.marginal μ) Q j l n (Projection.costAt (decay R k m₀) (coefficient α) n) := by
  let W := reweight (course F pivot last) μ ν
  let V := probes σ b s q W
  let C := e.alarm c₀ pivot last
  intro X₁ Y₁ Z₁ _ f a g₁ h₁
  refine Shield.Lattice.trail_opening (use := use) (X := Q) (μ := μ) (ν := ν) (z := z) (F := F)
     (P := panel σ b s q) (V := V) c₀ hu hv he hside hz h₀
    (hd C) (ha C) ?_ ?_ f a g₁ h₁
  · intro i hi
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
  exact fun _ _ _ hu _ => restricted g h hc hξ hk hq ht hn _ _ _ hu

end Spot

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
