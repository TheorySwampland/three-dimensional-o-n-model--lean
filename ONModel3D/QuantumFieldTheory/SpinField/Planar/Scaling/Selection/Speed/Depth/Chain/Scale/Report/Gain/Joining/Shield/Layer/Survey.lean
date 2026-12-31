module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Outlet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Room

/-! Use one payment and one disclosure order for all initial and
interior tests. The geometric hypotheses are pointwise on actual
sites or on the final cut. -/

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

structure Schedule (q : T → Spot L s.length) (σ : Sensor L) (b : U → B)
    (Z₀ : Zone H.balls) (D : Frontier.Layout T) (l : ℝ) (J F : Evidence (L.State B U)) : Prop where
  visit : ∀ i, Z₀.use i → l < dist Z₀.z (H.center i) →
    dist Z₀.z (H.center i) ≤ Z₀.outer + H.radius i/30 → Visit q σ b Z₀ D J F i

structure Finish (q : T → Spot L s.length) (σ : Sensor L) (b : U → B)
    (Z₀ : Zone H.balls) (D : Frontier.Layout T) (r l : ℝ) (Q : Ports (L.State B U))
    (I O : Finset Site) where
  position : Position (station σ b s q) Z₀
  cut : ∀ h, Legal Z₀ r h → Closed Z₀ h → (∀ p, dist Z₀.z p ≤ l → Inside Z₀ h p) →
    Sewn (board σ b) Q I O (position.raw h) (position.atoms h)
  arrived : ∀ {A Y Z : Type} (f : L.State B U → Y) (a : L.State B U → A) (g : Y → Z),
    Q.Test I O f a g →
    Schedule q σ b Z₀ D l (.record f) (.record (g ∘ f)) ∧
    ∀ h, Legal Z₀ r h → Closed Z₀ h → (∀ p, dist Z₀.z p ≤ l → Inside Z₀ h p) →
      position.Cover h (.record (g ∘ f))

structure Repeat (q : T → Spot L s.length) (σ : Sensor L) (b : U → B)
    (Z₀ : Zone H.balls) (D : Frontier.Layout T) (r l : ℝ) (t : T)
    (w : T → Weight L.region (L.State B U)) where
  position : Position (station σ b s q) Z₀
  arrived : Schedule q σ b Z₀ D l (probes σ b s q w t).full (probes σ b s q w t).fixed
  cut : ∀ h, Legal Z₀ r h → Closed Z₀ h → (∀ p, dist Z₀.z p ≤ l → Inside Z₀ h p) →
    Interior position t h w

variable (u : Room q H p D) (e : Priced q D d ξ K μ ν)
    (hc : Disclosure (b ∘ Prod.snd) s) (hξ : IsFreeBoundaryState betaChi ξ)
    (hk : (board σ b).Feeds K) (hq : ∀ i, (q i).Fits σ)

include u e hc hξ hk hq in
theorem initial (g : Finish q σ b Z₀ D r l Q I O) {Y' C : Type}
    (f : L.State B U → Y) (a₀ : L.State B U → C) (g' : Y → Y')
    (ht : Q.Test I O f a₀ g') :
    Raw.Screen Z₀ D r l (panel σ b s q) (probes σ b s q (reweight D μ ν)) μ
      (.record f) (.record (g' ∘ f)) a a θ (a₀ ∘ Prod.snd) := by
  obtain ⟨hv,hm⟩ := g.arrived _ _ _ ht
  refine screen hc hξ hk hq (fun i _ => e.initial i) (fun _ _ h => u.apart h)
    (extends_record _ _) (H.spacing u.split _) hv.visit ?_
  exact fun h _ _ hp hl hh hi => outer_end hξ hk e.tilted e.scalar ht hp hl hh
    (g.cut h hl hh hi) (hm h hl hh hi)

include u e hc hξ hk hq in
theorem repeat_at (g : Repeat q σ b Z₀ D r l t (reweight D μ ν))
    (ht : ∀ i, Z₀.use i → D.level t < D.level i) :
    let w := reweight D μ ν
    let V := probes σ b s q w
    Raw.Screen Z₀ D r l (panel σ b s q) V (w t) (V t).full (V t).fixed a a θ (V t).read.view := by
  obtain ⟨_,hw,he⟩ := e.bias t
  refine screen hc hξ hk hq (fun i hi => e.later (ht i hi)) (fun _ _ h => u.apart h)
    ((q t).adds σ b _) (H.spacing u.split _) g.arrived.visit ?_
  exact fun h _ _ hp hl hh hi => inner_end (g.cut h hl hh hi) hξ hk hw he hp hl hh

end Spot

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
