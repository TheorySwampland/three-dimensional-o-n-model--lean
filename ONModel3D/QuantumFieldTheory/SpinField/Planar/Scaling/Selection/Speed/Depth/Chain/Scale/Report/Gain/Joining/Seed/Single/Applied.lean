module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Crossing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Volume

/-! Read the actual seed posterior before and after shortening
its input. The scalar cost depends on the radius and the fixed
choices made before the finite trial. -/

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

local notation "trial" => (rw₀.volume t p hξ)

variable {k j : ℕ} {α δ β : ℝ} {Y : Type} {f : Draw L.region (L.State B U) → Y}
    [MeasurableSpace.CountableOrCountablyGenerated
      (Draw L.region (L.State B U)) (Draw L.region (L.State B U))]


set_option maxHeartbeats 750000 in
theorem applied (c : Choice R (ranks s.length R) k α δ β)
    (g : Scene L ℓ 0 v R o σ) (mask : Issue L s.length → Prop)
    (hs : Layer.Sensor.Reads σ rw₀) (hv : Visible g J F)
    (hc : History.Disclosure (b ∘ Prod.snd) s)
    (hw : 9*j ≤ 8*v) (hr : 512*Lattice.span R (ranks s.length R) k ≤ v)
    (hf : Enclosed (outer (g.mesh mask).balls (fun _ => True) o v (Lattice.span R (ranks s.length R) k))
      (j+2*Lattice.span R (ranks s.length R) k) F f)
    (hm : ∀ I : Finset (Query L s.length ℓ 0 v R o), (I : Set _).Pairwise (g.mesh mask).apart →
      wideLength v (Lattice.span R (ranks s.length R) k)+1 ≤ I.card →
      Zoom.Trail (g.mesh mask) (Lattice.span R (ranks s.length R) k) I →
      Frontier.moment (trial).weight.law
        (Raw.hits (W := L.State B U) (Spot.probes σ b s (spots g J mask) (fun _ => (trial).base)) (theta R)) I ≤
        gain R δ ^ I.card) :
    let μ : Weight L.region (L.State B U) := (trial).weight
    Posterior.Priced μ J F f
      (Projection.costAt (decay R (ranks s.length R) k) (coefficient α) v) :=
  by
  let μ : Weight L.region (L.State B U) := (trial).weight
  have : IsProbabilityMeasure μ.law := (trial).weight_prob
  exact crossing (μ := μ) (ν := (trial).base) c g mask hv hc hξ (Layer.Sensor.feeds rw₀ t hs) (actual rw₀ t p hξ σ)
    (base rw₀ t p hξ) (fun _ _ => rfl) (upper rw₀ t p hξ σ) hw hr hf hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single
end
