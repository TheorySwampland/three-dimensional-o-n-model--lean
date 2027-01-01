module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Initial
import Mathlib.Tactic.Linarith

/-! The half-window fits the paid strip. Every standing mask uses
its own priority order, fixed before starting the sweep. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield Shield.Layer Shield.Lattice
open scoped Classical ProbabilityTheory

open Joining.Experiment (Layout)
open Issue (source)
open Raw (Draw Weight Evidence)
open Layer.Sensor (board pins)
open Spot (panel station)
open Recovery.Letter (Word)
open Frontier.Letter.Physical (extract)
open March (Zone Legal Inside Closed)

variable {m n ℓ v R d : ℕ} {L : Layout m} {o : Space}
    {σ : Layer.Sensor L} {g : Scene L ℓ 0 v R o σ}
    {B U : Type} {b : U → B} {s : List (History.Stage (Word B m × U))}
    {mask : Issue L s.length → Prop}
    {D : Frontier.Layout (Query L s.length ℓ 0 v R o)}
    {Z : Zone (g.mesh mask).balls}
    {F J : Evidence (L.State B U)} {l r : ℝ}
    {u : Query L s.length ℓ 0 v R o}
    {h : Sweep.State (Query L s.length ℓ 0 v R o)}
    {i : L.Index}

open NonGaussian Carrier
open UniqueCFT.Report (Law)
open Joining.Experiment (Rows Prices)
open Frontier.Letter.Physical (feed_zero)
open Raw.Exchange (Carries original_carries tilt_carries)
open scoped ENNReal

variable [Fintype B] [Fintype U] [MeasurableSpace B] [MeasurableSpace U]
    [MeasurableSingletonClass B] [MeasurableSingletonClass U]
    [Nonempty B] [Nonempty U]
    {ρ : Tier.Route B (Word B m)} {J₀ : Word B m → Law U}
    {G : Balance.Book (Word B m) U}
    {ξ : ProbabilityMeasure (SpinConfiguration 2)}
    (rw₀ : Rows L B) (t : Balance.Track B ρ J₀ b G)
    (p : Prices L B) (hξ : IsFreeBoundaryState betaChi ξ)

local notation "trial" => rw₀.volume t p hξ

variable {k : ℕ} {α δ β : ℝ} {z : Site}
    [MeasurableSpace.CountableOrCountablyGenerated
      (Draw L.region (L.State B U)) (Draw L.region (L.State B U))]

def Products (k : ℕ) (g : Scene L ℓ 0 v R o σ) (b : U → B) (s : List (History.Stage (Word B m × U)))
    (μ ν : Weight L.region (L.State B U)) (δ : ℝ) :=
  ∀ J : Evidence (L.State B U), ∀ I : Finset (Query L s.length ℓ 0 v R o),
    (I : Set _).Pairwise (g.mesh (initial (n := s.length) σ J)).apart →
      wideLength v (Lattice.span R (ranks s.length R) k)+1 ≤ I.card →
      Zoom.Trail (g.mesh (initial (n := s.length) σ J)) (Lattice.span R (ranks s.length R) k) I →
      Frontier.moment μ.law
        (Raw.hits (Spot.probes σ b s (spots g J (initial σ J)) (fun _ => ν)) (theta R)) I ≤
        gain R δ ^ I.card

set_option maxHeartbeats 650000 in
theorem buffer (c : Choice R (ranks s.length R) k α δ β)
    (g : Scene L ℓ 0 v R (Shield.Lattice.axis 1 z) σ)
    (hs : Layer.Sensor.Reads σ rw₀)
    (hc : History.Disclosure (b ∘ Prod.snd) s)
    (hr : 512*Lattice.span R (ranks s.length R) k ≤ v)
    (hm : Products k g b s (trial).weight (trial).base δ) :
    Port.Control L (trial).weight ℓ v z
      (Projection.costAt (decay R (ranks s.length R) k) (coefficient α) v) := by
  refine ⟨R,σ,g,?_⟩
  intro J F hv Y f hf
  refine applied rw₀ t p hξ c g (initial σ J) hs hv hc
    (j := v/2) (by omega) hr ?_ (hm J)
  intro x y he hh
  refine hf x y he (fun i hi => hh i (hi.trans ?_))
  have h₀ : (v:ℝ) ≤ 2*(↑(v/2:ℕ):ℝ)+1 := by exact_mod_cast (show v ≤ 2*(v/2)+1 by omega)
  linarith only [h₀,c.big]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single
end
