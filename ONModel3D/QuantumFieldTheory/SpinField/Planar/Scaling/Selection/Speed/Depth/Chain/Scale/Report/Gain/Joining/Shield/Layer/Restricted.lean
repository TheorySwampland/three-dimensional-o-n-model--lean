module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Survey
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Discard

/-! Restrict the cut to the retained generations of the observation.
The march still runs on the full weighted table. -/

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

open Sweep (State)
open March (Inside Closed Legal)
open Raw.Exchange (patch)
variable [Fintype T] {Q : Ports (L.State B U)} {I O : Finset Site}
    {M : Position (station σ b s q) Z}
open Shield.Lattice (Mesh Space)
variable {r₀ k : ℕ} {c R : ℝ} {H : Mesh T R k} {p : ScaleMap H c r₀}
    {Z₀ : Zone H.balls}


open Delete (Neutral Knows shrink)
variable {P : Finset L.Index}

structure Restricted (q : T → Spot L s.length) (σ : Sensor L) (b : U → B)
    (Z₀ : Zone H.balls) (D : Frontier.Layout T) (r l : ℝ) (Q : Ports (L.State B U))
    (I O : Finset Site) (P : Finset L.Index) where
  uses : ∀ t, source (q t).home ∈ P
  single : ∀ t, Knows P ((panel σ b s q).one t)
  complete : ∀ t, Knows P ((panel σ b s q).all t)
  position : Position (Delete.station (station σ b s q) uses) Z₀
  cut : ∀ h, Legal Z₀ r h → Closed Z₀ h → (∀ p, dist Z₀.z p ≤ l → Inside Z₀ h p) →
    Sewn (shrink (board σ b) P) Q I O (position.raw h) (position.atoms h)
  arrived : ∀ {A Y Z : Type} (f : L.State B U → Y) (a : L.State B U → A) (g : Y → Z),
    Q.Test I O f a g →
    Knows P (.record f) ∧ Knows P (.record a) ∧
    Schedule q σ b Z₀ D l (.record f) (.record (g ∘ f)) ∧
    ∀ h, Legal Z₀ r h → Closed Z₀ h → (∀ p, dist Z₀.z p ≤ l → Inside Z₀ h p) →
      position.Cover h (.record (g ∘ f))

variable (u : Room q H p D) (e : Priced q D d ξ K μ ν)
    (hc : Disclosure (b ∘ Prod.snd) s) (hξ : IsFreeBoundaryState betaChi ξ)
    (hk : (board σ b).Feeds K) (hq : ∀ i, (q i).Fits σ)

include u e hc hξ hk hq in
theorem restricted (g : Restricted q σ b Z₀ D r l Q I O P)
    (hn : Neutral P μ ξ K d) {Y' C : Type}
    (f : L.State B U → Y) (a₀ : L.State B U → C) (g' : Y → Y')
    (ht : Q.Test I O f a₀ g') :
    Raw.Screen Z₀ D r l (panel σ b s q) (probes σ b s q (reweight D μ ν)) μ
      (.record f) (.record (g' ∘ f)) a a θ (a₀ ∘ Prod.snd) := by
  obtain ⟨hr,ha,hv,hm⟩ := g.arrived _ _ _ ht
  refine screen hc hξ hk hq (fun i _ => e.initial i) (fun _ _ h => u.apart h)
    (extends_record _ _) (H.spacing u.split _) hv.visit ?_
  intro h _ _ hp hl hh hi
  have hg := g.position.guard hl
  exact Delete.discard (N := station σ b s q) hξ hk hn hh (g.position.wall hl)
    ⟨hg.first,hg.bulk⟩ hp ht (g.cut h hl hh hi)
    (fun _ _ he => (hm h hl hh hi).cross hh ⟨fun _ e => (notMem_empty _ e).elim,he.symm⟩)
    (fun _ _ => e.scalar _ _) g.uses g.single g.complete hr ha

end Spot

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
