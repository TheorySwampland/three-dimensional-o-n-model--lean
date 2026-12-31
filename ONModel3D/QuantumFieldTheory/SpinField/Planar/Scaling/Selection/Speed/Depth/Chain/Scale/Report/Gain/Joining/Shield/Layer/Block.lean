module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Survey

/-! An inner renewal can compare any observation wholly contained
in the exchanged block. In particular this applies to a mark of a
separate single-generation exploration. -/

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

def Enclosed (g : Repeat q σ b Z₀ D r l t w) (f : Draw L.region (L.State B U) → Y) :=
  ∀ h, Legal Z₀ r h → Closed Z₀ h → (∀ p, dist Z₀.z p ≤ l → Inside Z₀ h p) →
    ∀ x y, f (splice (g.position.raw h) (g.position.atoms h) x y) = f y

theorem repeat_block (u : Room q H p D) (e : Priced q D d ξ K μ ν)
    (hc : Disclosure (b ∘ Prod.snd) s) (hξ : IsFreeBoundaryState betaChi ξ)
    (hk : (board σ b).Feeds K) (hq : ∀ i, (q i).Fits σ)
    (g : Repeat q σ b Z₀ D r l t (reweight D μ ν))
    (ht : ∀ i, Z₀.use i → D.level t < D.level i)
    (hf : Enclosed g y₀) :
    let w := reweight D μ ν
    let V := probes σ b s q w
    Raw.Screen Z₀ D r l (panel σ b s q) V (w t) (V t).full (V t).fixed a a θ y₀ := by
  obtain ⟨_,hw,he⟩ := e.bias t
  refine screen hc hξ hk hq (fun i hi => e.later (ht i hi)) (fun _ _ h => u.apart h)
    ((q t).adds σ b _) (H.spacing u.split _) g.arrived.visit ?_
  intro h x y hp hl hh hi
  have hcut := g.cut h hl hh hi
  let v := reweight D μ ν t
  exact interior hξ hk hw hh hl hp ((q t).adds σ b v)
    (fun _ hj => (q t).inside σ b v (disjoint_left.mp hcut.away hj))
    (fun _ _ => (q t).full_code σ b v) hcut.keep hcut.cover (fun _ _ => he _ _)
    (fun x y _ _ => hf h hl hh hi x y)

omit [Nonempty B] [Nonempty U] [Fintype T] in
theorem enclosed (g : Repeat q σ b Z₀ D r l t w)
    (hf : ∀ x y : Draw L.region (L.State B U), (∀ i : ↥L.region, dist Z₀.z (g.position.spin i.val) ≤ l → x.1 i = y.1 i) →
      (∀ i, dist Z₀.z (g.position.cell i) ≤ l → x.2 i = y.2 i) → y₀ x = y₀ y) :
    Enclosed g y₀ := by
  intro h _ _ hi x y
  apply hf
  · intro i he
    rw [Raw.Exchange.spin,ite_eq_left ((g.position.spin_mem i.property).mpr (hi _ he))]
  exact fun _ he => ite_eq_left (g.position.cell_mem.mpr (hi _ he))

end Spot

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
